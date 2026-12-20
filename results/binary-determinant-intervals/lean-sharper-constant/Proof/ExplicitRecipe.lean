import Proof.Explicit
import Proof.SubsetSums

/-! A directly executable choice of the dyadic block list for (3).
This also gives the strengthened inverse and prescribed-sum conclusions. -/
namespace BD
open Real Matrix Finset Presentation.DetRange

def dyadicBits (n : ℕ) := Nat.log 2 n - 2
def dyadicRecipe (n : ℕ) :=
  let k := dyadicBits n
  chunks k ((n-3-2*k)/8)

noncomputable section
variable {n k D q : ℕ}

lemma bits_bounds (hn : 1024 ≤ n) :
    8 ≤ dyadicBits n ∧ 4*2^(dyadicBits n) ≤ n ∧ n < 8*2^(dyadicBits n) := by
  have lg : 10 ≤ Nat.log 2 n := by
    have e := Nat.log_mono_right (b:=2) hn
    rw [show (1024:ℕ) = 2^10 by decide,Nat.log_pow (by decide : 1 < 2)] at e
    exact e
  have a : Nat.log 2 n = dyadicBits n + 2 := by unfold dyadicBits; omega
  have b := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have c := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [a,pow_add] at b
  rw [a,pow_succ,pow_add] at c
  omega

lemma dyadic_limit {e : ℕ} (p : 0 < n) (hb : n < 8*2^k)
    (ex : (k+3)*n ≤ 2*e+8*n) (hd : D^2 * 2^(8*n) ≤ n^n) : D < 2^e := by
  by_contra! h
  have z : n < 2^(k+3) := by rw [pow_add]; omega
  have g := Nat.pow_lt_pow_left z p.ne'
  rw [←pow_mul] at g
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) ex
  rw [pow_add,Nat.mul_comm 2 e,pow_mul 2 e 2] at t
  exact g.not_ge (t.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)).trans hd))

theorem dyadic_spec (hn : 1024 ≤ n) :
    Valid (dyadicRecipe n) (dyadicBits n) ∧
    cost (dyadicRecipe n) + 3 + 2*dyadicBits n ≤ n ∧
    ⌊explicitSize n⌋₊ < volume (dyadicRecipe n) := by
  let k := dyadicBits n
  let m := (n-3-2*k)/8
  obtain ⟨hk,lo,hi⟩ := bits_bounds hn
  change n < 8*2^k at hi
  change 4*2^k ≤ n at lo
  have missing := (overhead k hk).trans lo
  have p : m < 2^k := by unfold m; omega
  have l : 8*m+3+2*k ≤ n := by unfold m; omega
  have u : n ≤ 8*m+10+2*k := by unfold m; omega
  obtain ⟨v,_,b,e,c,h⟩ := chunks_spec k m p
  change Valid (chunks k m) k ∧ cost (chunks k m)+3+2*k ≤ n ∧
    ⌊explicitSize n⌋₊ < volume (chunks k m)
  refine ⟨?_,by omega,?_⟩
  · intro j hj
    obtain ⟨⟨i,rfl⟩,s⟩ := v j hj
    exact ⟨(dyadic i).block,by positivity,s⟩
  rw [c]
  apply dyadic_limit (by omega) hi _ (explicit_iff.mp le_rfl)
  nlinarith only [missing,lo,h,Nat.mul_le_mul_left k u]

theorem explicit_witness (hn : 1024 ≤ n) (hd : D ≤ ⌊explicitSize n⌋₊) :
    ∃ (U : Square n) (s j : Fin n), Binary U ∧ U.det = 1 ∧ U⁻¹ j s = (D:ℤ) ∧
      U s = pick s ∧ j ≠ s ∧ Binary (U.updateRow s (pick j)) ∧
      (U.updateRow s (pick j)).det = (D:ℤ) ∧ (U.updateRow s (pick j)).adjugate s s = 1 ∧
      ∑ i ∈ univ.erase j, |U⁻¹ i s| ≤ 6*(D:ℤ)+2^(dyadicBits n+1) := by
  obtain ⟨v,c,l⟩ := dyadic_spec hn
  obtain ⟨B,h,p,s,t⟩ := omit_units _ v
  obtain ⟨U,a,j,b,d,e,f,g,r,u,w,z⟩ :=
    mixed_radix B h (by omega : cost B + 3 + 2*dyadicBits n ≤ n) (D:=D) (by omega)
  exact ⟨U,a,j,b,d,e,f,g,r,u,w,z p⟩

theorem prescribed_explicit (hn : 1024 ≤ n) (lo : 0 < q)
    (hi : q ≤ ⌊explicitSize n⌋₊) : PositiveSystem q (n+49) ∧ EqualSubsets q (n+49) := by
  obtain ⟨v,c,l⟩ := dyadic_spec hn
  have s := prescribed_sum _ v c lo (by omega)
  exact ⟨s,s.subsets⟩

end
end BD

