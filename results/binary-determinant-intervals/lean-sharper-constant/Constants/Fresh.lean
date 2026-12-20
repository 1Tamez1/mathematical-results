import Constants.Detector

/-! A coordinate split certifies a short-span exclusion over every prime. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

def shortCost (n : ℕ) : ℝ := ((2*n:ℝ)*(2*n)+2)*(1/2:ℝ)^(n/3)

theorem one_short (P S : Finset X) (A : Matrix X X ℤ) (ha : 0 < a)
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
    apply adaptive_pivots P S A ha (f k) _ (by unfold N; omega)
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

lemma short_budget (h : 8192 ≤ n) (hs : 32*s ≤ n) :
    (n.choose s:ℝ) * shortCost n ≤ 1/4096 := by
  have hn : (8192:ℝ) ≤ n := by exact_mod_cast h
  have lt : 32*(s:ℝ) ≤ n := by exact_mod_cast hs
  have lower : (n:ℝ) ≤ 3*↑(n/3:ℕ)+2 := by exact_mod_cast (show n ≤ 3*(n/3)+2 by omega)
  have pl : 2*(n:ℝ)*(2*n)+2 ≤ (n:ℝ)^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)-5 by linarith) (sq_nonneg (n:ℝ)),
      show (2:ℝ) ≤ (n:ℝ)^2 by nlinarith]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4096),shortCost]
  apply le_trans (mul_le_mul (mul_le_mul (choose_bar (n:=n) (s:=s)
    (by omega) (by norm_num) fortyEight)
    (mul_le_mul_of_nonneg_right pl (by positivity)) (by positivity) (exp_pos _).le)
    (show (4096:ℝ) ≤ n by linarith) (by norm_num) (by positivity))
  have po : (n:ℝ)^3 = exp (3*log (n:ℝ)) := by rw [show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,
    exp_nat_mul,exp_log (npos h)]
  have po' : (1/2:ℝ)^(n/3) = exp (↑(n/3:ℕ)*(-log 2)) := by
    rw [exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  rw [po,po']
  conv_lhs => rhs; rw [←exp_log (npos h)]
  rw [← exp_add,← exp_add,← exp_add,exp_le_one_iff]
  linarith only [hn,lt,lower,x900 h,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (n/3))]

theorem fresh_bound (hn : 8192 ≤ Fintype.card X) (hs : 32*s ≤ Fintype.card X)
    (ha : 0 < a) (ht : (a+1)/2 ≤ 2^Fintype.card X)
    (bd : ∀ i j, |A i j| ≤ (2:ℤ)^Fintype.card X) :
    pr (fun w : Seeds X a => ¬Fresh A (s+1) (signal w)) ≤ 1/4096 := by
  obtain ⟨P,_,_,hp⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset X))
    (show (∅ : Finset X).card ≤ Fintype.card X/2 from Nat.zero_le _)
    (by rw [card_univ]; omega)
  let H (S : Finset X) (w : Seeds X a) :=
    ∃ p : Nat.Primes, vec (PF p) (signal w) ∈ rows (PF p) Aᵀ S
  apply le_trans (pr_union_le (univ.powersetCard s) H _ ?_)
  · rw [card_powersetCard,card_univ]; exact short_budget hn hs
  · intro w h
    unfold Fresh at h
    push Not at h
    obtain ⟨p,S,hS,e⟩ := h
    obtain ⟨U,hu,hun,hc⟩ := exists_subsuperset_card_eq (subset_univ S)
      (show S.card ≤ s by omega) (by rw [card_univ];omega)
    exact ⟨U,mem_powersetCard.mpr ⟨hun,hc⟩,p,rows_mono hu e⟩
  intro S h
  apply one_short P S Aᵀ ha ht (fun i j => bd j i) hp
  rw [(mem_powersetCard.mp h).2]; exact hs

end
end BD.Optim
