import Constants.ShiftHit

/-! Exclude sparse expressions involving one extra arbitrary bounded column. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

lemma more_pivots {I : Type} (P : Finset X) (S : Finset I) (A : I → X → ℤ) (ha : 0 < a)
    (g : Seeds X a → Place) (seen : ∀ u v, g (stitch P u v) = g u)
    (size : P.card + S.card + d ≤ Fintype.card X) :
    pr (fun w => vec (FieldAt (g w)) (signal w) ∈ rows (FieldAt (g w)) A S) ≤ (1/2:ℝ)^d := by
  rw [pr_stitch P]
  apply expect_le univ_nonempty
  intro u _
  let F := FieldAt (g u)
  let W := axes F P ⊔ rows F A S
  have room : finrank F W + d ≤ Fintype.card X := by
    apply le_trans _ size
    apply Nat.add_le_add_right
    apply le_trans (rank_sup_le _ _)
    rw [axes_rank]
    exact Nat.add_le_add_left (rows_rank_le _ _) _
  apply le_trans _ (signal_pivots W ha d room)
  apply pr_mono
  intro v hv
  rw [seen] at hv
  exact (W.sub_mem_iff_left (show vec F (signal (stitch P u v)) ∈ W from
    (show rows F A S ≤ W from le_sup_right) hv)).mp
    ((show axes F P ≤ W from le_sup_left) (stitch_delta P u v))

theorem more_short {I : Type} (P : Finset X) (S : Finset I) (A : I → X → ℤ) (ha : 0 < a)
    (ht : (a+1)/2 ≤ 2^Fintype.card X)
    (bd : ∀ i j, |A i j| ≤ (2:ℤ)^Fintype.card X)
    (hP : P.card = Fintype.card X/2)
    (hS : 32*S.card ≤ Fintype.card X) :
    pr (fun w : Seeds X a => ∃ p : Nat.Primes, vec (PF p) (signal w) ∈ rows (PF p) A S)
      ≤ shortCost (Fintype.card X) := by
  let N := Fintype.card X
  let T := S.image A ∪ Pᶜ.image pick
  let z : Seeds X a := fun _ _ => false
  let y (w : Seeds X a) := signal (stitch Pᶜ z w)
  have lowT (w) : low (insert (y w) T) := by
    intro v hv j
    rcases mem_insert.mp hv with e | e
    · subst v; exact (digit_limits _).trans (by exact_mod_cast ht)
    rcases mem_union.mp e with e | e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp e; exact bd i j
    obtain ⟨i,_,rfl⟩ := mem_image.mp e; exact digit_bound (bit_pick _ _) _
  have splitT (F : Type) [Field F] : rows F id T = rows F A S ⊔ axes F Pᶜ := by
    unfold T; rw [rows_union,rows_image,rows_image]; rfl
  have eq (F : Type) [Field F] (w : Seeds X a) :
      vec F (y w) ∈ rows F id T ↔ vec F (signal w) ∈ rows F id T := by
    have e : vec F (signal w) - vec F (y w) ∈ rows F id T := by
      rw [splitT]
      exact (show axes F Pᶜ ≤ rows F A S ⊔ axes F Pᶜ from le_sup_right)
        (stitch_delta Pᶜ z w)
    exact ⟨fun u => ((rows F id T).sub_mem_iff_left u).mp e,
      fun u => ((rows F id T).sub_mem_iff_right u).mp e⟩
  let f (k : slots (2*N)) (w) := probe (insert (y w) T) k
  let H (k) (w) := vec (FieldAt (f k w)) (signal w) ∈ rows (FieldAt (f k w)) A S
  let R (w : Seeds X a) := vec ℚ (signal w) ∈ rows ℚ id T
  have rat : pr R ≤ (1/2:ℝ)^(N/3) := by
    apply signal_pivots _ ha
    rw [splitT]
    have t := (rank_sup_le (rows ℚ A S) (axes ℚ Pᶜ)).trans
      (Nat.add_le_add (rows_rank_le _ _) (axes_rank _).le)
    rw [card_compl] at t
    unfold N; omega
  have lat (k) : pr (H k) ≤ (1/2:ℝ)^(N/3) := by
    apply more_pivots P S A ha (f k) _ (by unfold N; omega)
    intro u v
    have e : y (stitch P u v) = y u := by
      unfold y; congr 1; ext i; by_cases h : i ∈ P <;> simp [stitch,h]
    unfold f; rw [e]
  apply le_trans (b:=pr (fun w => R w ∨ ∃ k ∈ univ, H k w))
  · apply pr_mono
    rintro w ⟨p,hp⟩
    by_cases h : R w
    · exact Or.inl h
    have modp : vec (PF p) (y w) ∈ rows (PF p) id T := by
      apply (eq _ _).mpr
      rw [splitT]
      exact (show rows (PF p) A S ≤ _ from le_sup_left) hp
    obtain ⟨k,hk⟩ := bounded_drop T (y w) (lowT w) p (fun u => h ((eq _ _).mp u)) modp
    refine Or.inr ⟨k,mem_univ _,?_⟩
    change f k w = _ at hk
    unfold H; rw [hk]; exact hp
  apply (pr_or _ _).trans
  apply le_trans (add_le_add rat (pr_union_le univ H (fun _ x => x) (fun k _ => lat k)))
  simp only [slots,card_univ,Fintype.card_fin,N,shortCost]
  push_cast; exact le_of_eq (by ring)

def Along (A : Matrix X X ℤ) (y : X → ℤ) (m : ℕ) (u : X → ℤ) :=
  ∀ p : Nat.Primes, ∀ S : Finset X, S.card < m →
    vec (PF p) u ∉ grow (rows (PF p) Aᵀ S) (vec (PF p) y)

theorem along_bound {y : X → ℤ} (by' : ∀ i, |y i| ≤ (2:ℤ)^Fintype.card X) (hn : 8192 ≤ Fintype.card X) (hs : 32*(s+1) ≤ Fintype.card X)
    (ha : 0 < a) (ht : (a+1)/2 ≤ 2^Fintype.card X)
    (bd : ∀ i j, |A i j| ≤ (2:ℤ)^Fintype.card X) :
    pr (fun w : Seeds X a => ¬Along A y (s+1) (signal w)) ≤ 1/4096 := by
  obtain ⟨P,_,_,hp⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset X))
    (show (∅ : Finset X).card ≤ Fintype.card X/2 from Nat.zero_le _)
    (by rw [card_univ]; omega)
  let H (S : Finset X) (w : Seeds X a) :=
    ∃ p : Nat.Primes, vec (PF p) (signal w) ∈ grow (rows (PF p) Aᵀ S) (vec (PF p) y)
  apply le_trans (pr_union_le (univ.powersetCard s) H _ ?_)
  · rw [card_powersetCard,card_univ]; exact short_budget hn (by omega)
  · intro w h
    unfold Along at h
    push Not at h
    obtain ⟨p,S,hS,e⟩ := h
    obtain ⟨U,hu,hun,hc⟩ := exists_subsuperset_card_eq (subset_univ S)
      (show S.card ≤ s by omega) (by rw [card_univ];omega)
    exact ⟨U,mem_powersetCard.mpr ⟨hun,hc⟩,p,(sup_le_sup (rows_mono hu) (le_refl _)) e⟩
  intro S h
  let B : X ⊕ Unit → X → ℤ := Sum.elim (fun i => Aᵀ i) (fun _ => y)
  let U := insert (Sum.inr () : X ⊕ Unit) (S.map (Function.Embedding.inl : X ↪ X ⊕ Unit))
  have cut (F : Type) [Field F] : grow (rows F Aᵀ S) (vec F y) ≤ rows F B U := by
    refine grow_le.mpr ⟨rows_le.mpr ?_,mem_rows (A:=B) (mem_insert_self _ _)⟩
    exact fun i hi => mem_rows (i:=Sum.inl i) (A:=B) (mem_insert_of_mem (mem_map.mpr ⟨i,hi,rfl⟩))
  apply le_trans _ (more_short P U B ha ht ?_ hp ?_)
  · apply pr_mono
    rintro w ⟨p,hp⟩
    exact ⟨p,cut _ hp⟩
  · rintro (i|i) j
    · exact bd j i
    exact by' j
  have t := card_insert_le (Sum.inr () : X ⊕ Unit) (S.map (Function.Embedding.inl : X ↪ X ⊕ Unit))
  rw [card_map,(mem_powersetCard.mp h).2] at t
  unfold U;omega

end
end BD.Optim
