import Constants.TiltedFresh

/-! A rational information set and one coordinate detect every genuine rank drop. -/
namespace BD.Optim.Drive
open Real Matrix Module Finset Submodule Presentation.DetRange Amplify Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X J K : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Field K]
  {A : Matrix X X ℤ} {n m d j k : ℕ}

lemma off_axes {T : Finset X} {z : X → K} (h : z ∈ axes K T) {i : X} (e : i ∉ T) :
    z i = 0 := by
  let V := LinearMap.ker (LinearMap.proj i : (X → K) →ₗ[K] K)
  have incl : axes K T ≤ V := by
    apply rows_le.mpr
    intro j hj
    have ne : i ≠ j := by rintro rfl;exact e hj
    rw [vec_pick]
    change axis K j i = 0
    simp [axis,ne]
  exact incl h

lemma detect_one (V : Submodule K (X → K)) :
    ∃ T : Finset X, finrank K V + T.card = Fintype.card X ∧
      ∀ w ∉ V, ∃ i : X, w ∉ (V ⊔ axes K (T.erase i) : Submodule K (X → K)) := by
  obtain ⟨T,_,he,hc⟩ := pivots V pick univ
  have top : rows K (pick (X:=X)) univ = ⊤ := axes_all
  rw [top,sup_top_eq] at he
  rw [top,sup_top_eq,finrank_top,finrank_pi] at hc
  have a := finrank_sup_add_finrank_inf_eq V (axes K T)
  change V ⊔ axes K T = ⊤ at he
  rw [he,finrank_top,finrank_pi,axes_rank] at a
  have disj : V ⊓ axes K T = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨T,hc,fun w hw => ?_⟩
  have full : w ∈ (V ⊔ axes K T : Submodule K (X → K)) := by rw [he];trivial
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp full
  have nz : z ≠ 0 := fun h => hw (by simpa [h] using hu)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  refine ⟨i,fun hb => ?_⟩
  obtain ⟨u',hu',z',hz',e⟩ := Submodule.mem_sup.mp hb
  have az : z-z' ∈ V ⊓ axes K T := by
    refine ⟨?_,(axes K T).sub_mem hz (rows_mono (erase_subset _ _) hz')⟩
    rw [show z-z' = u'-u by linear_combination -e]
    exact V.sub_mem hu' hu
  rw [disj,Submodule.mem_bot,sub_eq_zero] at az
  apply hi;rw [az];exact off_axes hz' (notMem_erase i T)


def smallPrice (n s : ℕ) := ((2*n:ℝ)*(2*n)+1)*(1/2:ℝ)^(n-(2*s+1))
def cost (n s : ℕ) := (1+n:ℝ)*smallPrice n s

variable {a : ℕ}

theorem projection (P S : Finset X) (A : Matrix X X ℤ) (ha : 0 < a)
    (ht : (a+1)/2 ≤ 2^Fintype.card X)
    (bd : ∀ i j, |A i j| ≤ (2:ℤ)^Fintype.card X)
    (hP : P.card ≤ S.card+1)
    (hS : 2*S.card+1 ≤ Fintype.card X) :
    pr (fun w : Seeds X a => vec ℚ (signal w) ∉ (rows ℚ A S ⊔ axes ℚ Pᶜ :
        Submodule ℚ (X → ℚ)) ∧ ∃ p : Nat.Primes, vec (PF p) (signal w) ∈ rows (PF p) A S)
      ≤ smallPrice (Fintype.card X) S.card := by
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
  have lat (k) : pr (H k) ≤ (1/2:ℝ)^(N-(2*S.card+1)) := by
    apply adaptive_pivots P S A ha (f k) _ (by unfold N; omega)
    intro u v
    have e : y (stitch P u v) = y u := by
      unfold y; congr 1; ext i; by_cases h : i ∈ P <;> simp [stitch,h]
    unfold f; rw [e]

  apply le_trans (pr_union_le univ H _ (fun k _ => lat k))
  · simp only [slots,card_univ,Fintype.card_fin,N,smallPrice];push_cast;exact le_rfl
  rintro w ⟨neg,p,hp⟩
  have h : vec ℚ (signal w) ∉ rows ℚ id T := by rw [splitT];exact neg
  have modp : vec (PF p) (y w) ∈ rows (PF p) id T := by
    apply (eq _ _).mpr
    rw [splitT]
    exact (show rows (PF p) A S ≤ _ from le_sup_left) hp
  obtain ⟨k,hk⟩ := bounded_drop T (y w) (lowT w) p (fun u => h ((eq _ _).mp u)) modp
  refine ⟨k,mem_univ _,?_⟩
  change f k w = _ at hk
  unfold H; rw [hk]; exact hp

theorem full_projection (S : Finset X) (A : Matrix X X ℤ) (ha : 0 < a)
    (ht : (a+1)/2 ≤ 2^Fintype.card X)
    (bd : ∀ i j, |A i j| ≤ (2:ℤ)^Fintype.card X)
    (hS : 2*S.card+1 ≤ Fintype.card X) :
    pr (fun w : Seeds X a => ∃ p : Nat.Primes, vec (PF p) (signal w) ∈ rows (PF p) A S)
      ≤ cost (Fintype.card X) S.card := by
  let N := Fintype.card X
  obtain ⟨T,sz,test⟩ := detect_one (rows ℚ A S)
  let H (i : X) (w : Seeds X a) := vec ℚ (signal w) ∉ (rows ℚ A S ⊔ axes ℚ (T.erase i) :
        Submodule ℚ (X → ℚ)) ∧ ∃ p : Nat.Primes, vec (PF p) (signal w) ∈ rows (PF p) A S
  let R (w : Seeds X a) := vec ℚ (signal w) ∈ rows ℚ A S
  have dim := rows_rank_le (K:=ℚ) A S
  have rat : pr R ≤ smallPrice N S.card := by
    have e : pr R ≤ (1/2:ℝ)^(N-(2*S.card+1)) :=
      signal_pivots _ ha _ (by unfold N;omega)
    apply e.trans
    exact le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg (N:ℝ)])
  have lat (i) : pr (H i) ≤ smallPrice N S.card := by
    have hs : (T.erase i)ᶜ.card ≤ S.card+1 := by
      rw [card_compl]
      have := card_le_card (show T ⊆ insert i (T.erase i) from by
        intro j hj;by_cases e : j = i
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (mem_erase.mpr ⟨e,hj⟩))
      have := card_insert_le i (T.erase i)
      omega
    simpa only [compl_compl] using projection (T.erase i)ᶜ S A ha ht bd hs hS
  apply le_trans (b:=pr (fun w => R w ∨ ∃ i ∈ univ, H i w))
  · apply pr_mono
    intro w hp
    by_cases h : R w
    · exact Or.inl h
    obtain ⟨i,hi⟩ := test _ h
    exact Or.inr ⟨i,mem_univ _,hi,hp⟩
  apply (pr_or _ _).trans
  apply le_trans (add_le_add rat (pr_union_le univ H (fun _ x => x) (fun k _ => lat k)))
  simp [cost,N,add_mul]

end
end BD.Optim.Drive
