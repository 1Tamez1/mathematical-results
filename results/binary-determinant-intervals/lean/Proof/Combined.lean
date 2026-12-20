import Proof.Explicit
import Proof.GramBound
import Proof.Distance
import Proof.Signed

/-! A sharper uniform constant by joining the two constructions.
Whenever the refresh experiment would exceed its order budget,
the explicit mixed-radix construction suffices. -/
namespace BD
open Real Matrix Finset Presentation.DetRange
open scoped Classical
noncomputable section

variable {n d : ℕ}

lemma maximum_square (n : ℕ) : (M n)^2 ≤ n^n := by
  obtain ⟨A,b,v⟩ := maximizer n
  let H := A.map (Int.castRingHom ℝ)
  have e : H.det = (A.det:ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have norm (i : Fin n) : H i ⬝ᵥ H i ≤ (n:ℝ) := by
    have t (j : Fin n) : H i j * H i j ≤ 1 := by
      rcases b i j with u|u <;> simp [H,u]
    exact (sum_le_sum (s:=univ) (fun j _ => t j)).trans_eq (by simp)
  have q := (hadamard_sq H).trans (prod_le_prod
    (fun i _ => dot_self_nonneg (H i)) (fun i _ => norm i))
  rw [e,prod_const,card_univ,Fintype.card_fin] at q
  rw [← v,← Nat.cast_le (α:=ℝ),Nat.cast_pow,Int.cast_natAbs,Int.cast_abs,sq_abs,Nat.cast_pow]
  exact q

namespace Combined

def c : ℝ := 10000000000

lemma c_pos : 0 < c := by norm_num [c]

lemma fallback (hn : 2^20 ≤ n) (hd : d ≤ M n) : Realized (2*n-10001) d := by
  let u := 2*n-10001
  have h : n ≤ u := by unfold u; omega
  have z : 8*u ≤ 20*(u-n) := by unfold u; omega
  apply full_range (by omega)
  change d^2 * 2^(8*u) ≤ u^u
  calc
    _ ≤ n^n * 2^(20*(u-n)) := Nat.mul_le_mul
      ((Nat.pow_le_pow_left hd 2).trans (maximum_square _))
      (Nat.pow_le_pow_right (by decide) z)
    _ ≤ n^n * n^(u-n) := by rw [pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ ≤ _ := by rw [←pow_add,Nat.add_sub_of_le h]; exact Nat.pow_le_pow_left h _

lemma compressed {t : ℕ} (h : Scale n t) (hd : d ≤ M n) :
    Realized (n+9300*t) d := by
  haveI : NeZero n := ⟨by have := h.size; omega⟩
  obtain ⟨A,b,e⟩ := maximizer n
  obtain ⟨Y,fy,dy,B,size,bb,nB,dt,df⟩ :=
    constant_deficiency h b (maxi_vol e).1 (maxi_vol e).2
  rw [←Int.natCast_natAbs,e] at dt
  exact finish_transfer_tight h size bb nB df ((Int.ofNat_le.mpr hd).trans dt)

theorem reserve (hn : 2 ≤ n) (hd : d ≤ M n) :
    ∃ u, Realized u d ∧ u+1 ≤ n+added c n := by
  have lo := log_lower hn
  by_cases large : 2^20 ≤ n
  · have one : 1 ≤ log (n:ℝ) := by
      have l := log_le_log (by norm_num : (0:ℝ) < 2^2)
        (show (2:ℝ)^2 ≤ n by exact_mod_cast (show 2^2 ≤ n by omega))
      rw [log_pow] at l
      push_cast at l
      linarith [log_two_lower]
    let t := ⌈1000000 * log (n:ℝ)⌉₊
    have above : (t:ℝ) < 1000000 * log (n:ℝ)+1 :=
      Nat.ceil_lt_add_one (by linarith)
    have below : 1000000 * log (n:ℝ) ≤ t := Nat.le_ceil _
    have room : 10000*t ≤ added c n + 10000 := by
      rw [← Nat.cast_le (α:=ℝ),added]
      unfold c
      push_cast
      linarith [Nat.le_ceil (10000000000 * log (n:ℝ))]
    have tall : 1000000 ≤ t := by
      rw [←Nat.cast_le (α:=ℝ)]
      push_cast
      linarith
    by_cases h : 10000*t ≤ n
    · have hscale : Scale n t := by
        refine ⟨tall,h,?_⟩
        rw [← log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega))]
        linarith
      exact ⟨_,compressed hscale hd,by omega⟩
    exact ⟨_,fallback large hd,by omega⟩
  have e : 2*2^20-10001+1 ≤ added c n := by
    rw [← Nat.cast_le (α:=ℝ),added]
    apply le_trans _ (Nat.le_ceil _)
    norm_num [c]
    linarith
  exact ⟨_, fallback (n:=2^20) le_rfl (hd.trans (M_mono (by omega))),by omega⟩

theorem endpoint (hn : 2 ≤ n) : M n ≤ bStar (n+added c n) := by
  apply lower_bStar
  intro d hd
  obtain ⟨u,r,h⟩ := reserve hn hd
  exact r.pad (by omega)

theorem interval (hn : 2 ≤ n) {D : ℤ} (hd : |D| ≤ (M n:ℤ)) :
    ∃ (U : Square (n+⌈10000000000*log (n:ℝ)⌉₊))
      (s j : Fin (n+⌈10000000000*log (n:ℝ)⌉₊)),
      Binary U ∧ U.det = 1 ∧ U⁻¹ j s = D ∧ Binary (U.updateRow s (pick j)) ∧
        (U.updateRow s (pick j)).det = D := by
  change Entry (n + added c n) D
  have dn : D.natAbs ≤ M n := by
    rw [←Int.ofNat_le,Int.natCast_natAbs]
    exact hd
  obtain ⟨u,r,h⟩ := reserve hn dn
  have v := realized_iff.mp r
  by_cases p : 0 ≤ D
  · rw [Int.natCast_natAbs,abs_of_nonneg p] at v
    exact v.pad (by omega)
  rw [Int.natCast_natAbs,abs_of_neg (by omega : D < 0)] at v
  simpa only [neg_neg] using v.negSucc.pad h

theorem gaps (hn : 2 ≤ n) :
    0 ≤ log (M n) - log (b n) ∧
    log (M n) - log (b n) ≤ log (M n) - log (bStar n) ∧
    log (M n) - log (bStar n) ≤ 10000000002 * log (n:ℝ)^2 := by
  have t := logarithms_of_transfer c_pos (fun {_} => endpoint) hn
  rw [show c+2 = 10000000002 by norm_num [c]] at t
  exact t

theorem distance {h : ℕ} (hn : 2 ≤ n) (o : HadamardOrder h) (p : 0 < h) (le : h ≤ n+1) :
    0 ≤ log (H n) - log (bStar n) ∧
    log (H n) - log (bStar n) ≤ 2*((n:ℝ)+1-h) + 10000000002*log (n:ℝ)^2 := by
  have u := signGap_distance o p le
  rw [←signGap_eq,Nat.cast_add,Nat.cast_one] at u
  have t := log_le_log (M_pos n) (binary_upper n)
  obtain ⟨x,y,z⟩ := gaps hn
  constructor <;> linarith

end Combined
end
end BD
