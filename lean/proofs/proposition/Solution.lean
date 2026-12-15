import Target
import Mathlib

private def fanoIncidence (p b : Fin 7) : Prop :=
  let d := (p.val + 7 - b.val) % 7
  d = 0 ∨ d = 1 ∨ d = 3

private instance (p b : Fin 7) : Decidable (fanoIncidence p b) := by
  unfold fanoIncidence
  infer_instance

private theorem tested_unique {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (h : (Finset.univ.filter p).card = 1) :
    ∃! x, p x := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
  refine ⟨x,?_,?_⟩
  · exact (Finset.mem_filter.mp (show x ∈ Finset.univ.filter p from by rw [hx]; simp)).2
  · intro z hz
    have hm : z ∈ (Finset.univ : Finset α).filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ z,hz⟩
    exact Finset.mem_singleton.mp (hx ▸ hm)

private theorem fano_design : frasserSameDegree_IsDesign fanoIncidence 3 := by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · have h : ∀ p q : Fin 7, p ≠ q → ((Finset.univ : Finset (Fin 7)).filter
      (fun b => fanoIncidence p b ∧ fanoIncidence q b)).card = 1 := by decide
    exact fun p q hp => tested_unique _ (h p q hp)
  · have h : ∀ b c : Fin 7, b ≠ c → ((Finset.univ : Finset (Fin 7)).filter
      (fun p => fanoIncidence p b ∧ fanoIncidence p c)).card = 1 := by decide
    exact fun b c hb => tested_unique _ (h b c hb)
  · have h : ∀ p : Fin 7, ((Finset.univ : Finset (Fin 7)).filter
      (fun b => fanoIncidence p b)).card = 3 := by decide
    intro p
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact h p
  · have h : ∀ b : Fin 7, ((Finset.univ : Finset (Fin 7)).filter
      (fun p => fanoIncidence p b)).card = 3 := by decide
    intro b
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact h b

private def rookAdj (x y : Fin 9) : Prop :=
  x ≠ y ∧ (x.val / 3 = y.val / 3 ∨ x.val % 3 = y.val % 3)

private def rook : SimpleGraph (Fin 9) where
  Adj := rookAdj
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (x y : Fin 9) : Decidable (rook.Adj x y) := by
  change Decidable (rookAdj x y)
  unfold rookAdj
  infer_instance

private theorem rook_degree (x : Fin 9) : Nat.card {y // rook.Adj x y} = 4 := by
  have h : ∀ x : Fin 9, ((Finset.univ : Finset (Fin 9)).filter (rook.Adj x)).card = 4 := by
    decide
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact h x

private theorem rook_common_card (x y : Fin 9) (hxy : x ≠ y) (hn : ¬ rook.Adj x y) :
    Nat.card {z // rook.Adj x z ∧ rook.Adj z y} = 2 := by
  have h : ∀ x y : Fin 9, x ≠ y → ¬ rook.Adj x y →
    ((Finset.univ : Finset (Fin 9)).filter (fun z => rook.Adj x z ∧ rook.Adj z y)).card = 2 := by decide
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact h x y hxy hn

private theorem rook_common_nonempty (x y : Fin 9) (hxy : x ≠ y) (hn : ¬ rook.Adj x y) :
    Nonempty {z // rook.Adj x z ∧ rook.Adj z y} := by
  exact (Nat.card_pos_iff.mp (show 0 < Nat.card {z // rook.Adj x z ∧ rook.Adj z y} by
    rw [rook_common_card x y hxy hn]
    decide)).1

private theorem rook_connected : rook.Connected := by
  constructor
  intro x y
  by_cases hxy : x = y
  · subst y
    exact ⟨.nil⟩
  by_cases h : rook.Adj x y
  · exact h.reachable
  · obtain ⟨z,h₁,h₂⟩ := rook_common_nonempty x y hxy h
    exact ⟨.cons h₁ (.cons h₂ .nil)⟩

private theorem rook_dist_two (x y : Fin 9) (hxy : x ≠ y) (hn : ¬ rook.Adj x y) :
    rook.dist x y = 2 := by
  obtain ⟨z,h₁,h₂⟩ := rook_common_nonempty x y hxy hn
  have hle : rook.dist x y ≤ 2 := SimpleGraph.dist_le (.cons h₁ (.cons h₂ .nil))
  have hne0 : rook.dist x y ≠ 0 := fun h => hxy (rook_connected.dist_eq_zero_iff.mp h)
  have hne1 : rook.dist x y ≠ 1 := fun h => hn (SimpleGraph.dist_eq_one_iff_adj.mp h)
  omega

private theorem walk_length_two_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) (h : w.length = 2) :
    w.support = [x,w.getVert 1,y] ∧ G.Adj x (w.getVert 1) ∧ G.Adj (w.getVert 1) y := by
  cases w with
  | nil => simp at h
  | cons h₁ t =>
    cases t with
    | nil => simp at h
    | cons h₂ t =>
      cases t with
      | nil => exact ⟨rfl,h₁,h₂⟩
      | cons h₃ t => simp at h

private theorem rook_count_two (x y : Fin 9) (hxy : x ≠ y) (hn : ¬ rook.Adj x y) :
    frasserSameDegree_geodesicCount rook x y = 2 := by
  have hd := rook_dist_two x y hxy hn
  have len (w : rook.Walk x y) (h : ∀ w' : rook.Walk x y, w.length ≤ w'.length) :
      w.length = 2 := by
    obtain ⟨z,h₁,h₂⟩ := rook_common_nonempty x y hxy hn
    have low := SimpleGraph.dist_le w
    have high : w.length ≤ 2 := h (.cons h₁ (.cons h₂ .nil))
    omega
  let shortest := {w : rook.Walk x y // ∀ w' : rook.Walk x y, w.length ≤ w'.length}
  let common := {z : Fin 9 // rook.Adj x z ∧ rook.Adj z y}
  let toCommon (w : shortest) : common :=
    ⟨w.val.getVert 1,(walk_length_two_support w.val (len _ w.property)).2⟩
  let fromCommon (z : common) : shortest :=
    ⟨.cons z.property.1 (.cons z.property.2 .nil), fun w => by
      change 2 ≤ w.length
      simpa only [hd] using SimpleGraph.dist_le w⟩
  let equiv : shortest ≃ common := {
    toFun := toCommon
    invFun := fromCommon
    left_inv := fun w => by
      apply Subtype.ext
      apply SimpleGraph.Walk.ext_support
      change [x,w.val.getVert 1,y] = w.val.support
      exact (walk_length_two_support w.val (len _ w.property)).1.symm
    right_inv := fun z => Subtype.ext rfl }
  change Nat.card shortest = 2
  exact (Nat.card_congr equiv).trans (rook_common_card x y hxy hn)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hmax : frasserSameDegree_HasMaximumMultiplicity rook 2 := by
    refine ⟨fun x y hxy hn => (rook_count_two x y hxy hn).le,?_⟩
    exact ⟨0,4,by decide,by decide,rook_count_two 0 4 (by decide) (by decide)⟩
  obtain ⟨J,_,⟨e⟩⟩ := h 7 3 2 fanoIncidence (by decide) (by decide) fano_design 9 rook
    rook_connected rook_degree hmax
  let f : (Fin 7 × Fin 2) → Fin 9 := fun x => e.symm (Sum.inl x)
  have hf : Function.Injective f := fun _ _ hxy => Sum.inl.inj (e.symm.injective hxy)
  have hh := Fintype.card_le_of_injective f hf
  simp at hh
