import Mathlib


def frasserSameDegree_IsDesign {v : ℕ} (I : Fin v → Fin v → Prop) (k : ℕ) : Prop :=
  v = k * (k - 1) + 1 ∧
  (∀ p q, p ≠ q → ∃! b, I p b ∧ I q b) ∧
  (∀ b c, b ≠ c → ∃! p, I p b ∧ I p c) ∧
  (∀ p : Fin v, Nat.card {b : Fin v // I p b} = k) ∧
  (∀ b : Fin v, Nat.card {p : Fin v // I p b} = k)

abbrev frasserSameDegree_Flag {v : ℕ} (I : Fin v → Fin v → Prop) :=
  {f : Fin v × Fin v // I f.1 f.2}

abbrev frasserSameDegree_Vertex {v : ℕ} (I : Fin v → Fin v → Prop) (K : ℕ) :=
  (Fin v × Fin K) ⊕ frasserSameDegree_Flag I

abbrev frasserSameDegree_expansionAdj {v K : ℕ} {I : Fin v → Fin v → Prop} :
    frasserSameDegree_Vertex I K → frasserSameDegree_Vertex I K → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x ≠ y
  | .inl x, .inr f => x.1 = f.val.1
  | .inr f, .inl x => x.1 = f.val.1
  | .inr f, .inr g => f.val.2 = g.val.2 ∧ f ≠ g

def frasserSameDegree_expansion {v : ℕ} (I : Fin v → Fin v → Prop) (K : ℕ) :
    SimpleGraph (frasserSameDegree_Vertex I K) where
  Adj := frasserSameDegree_expansionAdj
  symm := ⟨by
    rintro (x | f) (y | g) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | f) h <;> exact h.2 rfl⟩

noncomputable def frasserSameDegree_geodesicCount {n : ℕ} (H : SimpleGraph (Fin n)) (x y : Fin n) : ℕ :=
  Nat.card {w : H.Walk x y // ∀ w' : H.Walk x y, w.length ≤ w'.length}

def frasserSameDegree_HasMaximumMultiplicity {n : ℕ} (H : SimpleGraph (Fin n)) (K : ℕ) : Prop :=
  (∀ x y, x ≠ y → ¬ H.Adj x y → frasserSameDegree_geodesicCount H x y ≤ K) ∧
  (∃ x y, x ≠ y ∧ ¬ H.Adj x y ∧ frasserSameDegree_geodesicCount H x y = K)



def wishpool_target_prop : Prop :=
  ∀ (v k K : ℕ) (I : Fin v → Fin v → Prop),
    3 ≤ k → 0 < K → frasserSameDegree_IsDesign I k →
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.Connected →
      (∀ x : Fin n, Nat.card {y : Fin n // H.Adj x y} = k + K - 1) →
      frasserSameDegree_HasMaximumMultiplicity H K →
      ∃ J : Fin v → Fin v → Prop, frasserSameDegree_IsDesign J k ∧ Nonempty (H ≃g frasserSameDegree_expansion J K)
