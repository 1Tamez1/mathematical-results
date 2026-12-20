import Proof.Density
import Proof.MixedRadix

/-! A finite, executable choice of block list. The largest fitting tensor
radix is followed by the distinct powers of two in the remainder. -/
namespace BD
open Real Presentation.DetRange

def digitsNeeded (n : ℕ) := Nat.log 2 n + 1
def capacity (n : ℕ) := (n-3-2*digitsNeeded n)/8

def finiteTensor (m d : ℕ) := ∃ i j : Fin (digitsNeeded m), d = 2^i.val * 12^j.val

instance finiteTensorDecidable (m : ℕ) : DecidablePred (finiteTensor m) :=
  fun _ => by unfold finiteTensor; infer_instance

def mainRadix (m : ℕ) := Nat.findGreatest (finiteTensor m) m

def chunkStep (lower : ℕ → List ℕ) (k r : ℕ) : List ℕ :=
  if r < 2^k then lower r else 2^k :: lower (r-2^k)

def chunks (k : ℕ) : ℕ → List ℕ :=
  (List.range k).foldl chunkStep (fun _ => [])

lemma chunks_succ (k r : ℕ) : chunks (k+1) r =
    if r < 2^k then chunks k r else 2^k :: chunks k (r-2^k) := by
  rw [chunks,List.range_succ,List.foldl_append]
  rfl

def recipe (n : ℕ) : List ℕ :=
  let m := capacity n
  let d := mainRadix m
  let r := m-d
  d :: chunks (digitsNeeded r) r

def guaranteed (n : ℕ) := volume (recipe n) - 1

variable {m d n k r : ℕ}

theorem finiteTensor_iff (hd : d ≤ m) : finiteTensor m d ↔ Generated d := by
  constructor
  · rintro ⟨i,j,h⟩; exact ⟨_,_,h⟩
  rintro ⟨i,j,rfl⟩
  have pi : 0 < 2^i := by positivity
  have pj : 0 < 12^j := by positivity
  have up : m < 2^digitsNeeded m := Nat.lt_pow_succ_log_self (by decide) _
  have bound (u : ℕ) (h : 2^u ≤ m) : u < digitsNeeded m := by
    by_contra! h'
    exact up.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h').trans h)
  have hi := (Nat.le_mul_of_pos_right (2^i) pj).trans hd
  have hj := (Nat.pow_le_pow_left (by decide : 2 ≤ 12) j).trans
    ((Nat.le_mul_of_pos_left _ pi).trans hd)
  exact ⟨⟨i,bound i hi⟩,⟨j,bound j hj⟩,rfl⟩

lemma main_spec (hm : 0 < m) :
    Generated (mainRadix m) ∧ mainRadix m ≤ m ∧
    ∀ d ≤ m, Generated d → d ≤ mainRadix m := by
  have h : finiteTensor m 1 := (finiteTensor_iff hm).mpr (by simpa using dyadic 0)
  have le : mainRadix m ≤ m := Nat.findGreatest_le _
  exact ⟨(finiteTensor_iff le).mp (Nat.findGreatest_spec hm h),le,
    fun _ e g => Nat.le_findGreatest e ((finiteTensor_iff e).mpr g)⟩

theorem main_near {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ, N ≤ m → (m:ℝ) ≤ (1+ε)*mainRadix m := by
  obtain ⟨N,p,ap⟩ := tensor_approx hε
  refine ⟨N,p,?_⟩
  intro m hm
  obtain ⟨d,g,lo,hi⟩ := ap m (by exact_mod_cast hm)
  have e := (main_spec (p.trans_le hm)).2.2 d (by exact_mod_cast lo) g
  exact hi.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast e) (by positivity))

lemma digits_gt (n : ℕ) : n < 2^digitsNeeded n :=
  Nat.lt_pow_succ_log_self (by decide) _

lemma digits_mono : Monotone digitsNeeded :=
  fun _ _ h => Nat.add_le_add_right (Nat.log_mono_right h) _

lemma digits_range (n : ℕ) : 2^digitsNeeded n ≤ 2*(n+1) := by
  rcases Nat.eq_zero_or_pos n with rfl|p
  · simp [digitsNeeded]
  rw [digitsNeeded,pow_succ']
  exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self _ p.ne').trans (Nat.le_succ _))

lemma chunks_spec (k r : ℕ) (p : r < 2^k) :
    Powers (chunks k r) k ∧ (chunks k r).sum = r ∧ cost (chunks k r) ≤ 8*r ∧
    ∃ e : ℕ, volume (chunks k r) = 2^e ∧ 4*k*r ≤ e + 8*2^k + k*k := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using p
    subst r
    exact ⟨by simp [chunks,Powers],rfl,by simp [chunks,cost],0,by simp [volume,chunks],by simp⟩
  | succ k ih =>
    rw [pow_succ] at p ⊢
    rw [chunks_succ]
    split
    next small =>
      obtain ⟨v,b,c,e,w,h⟩ := ih r small
      exact ⟨v.next,b,c,e,w,by nlinarith only [h,small]⟩
    next big =>
      let s := r-2^k
      have eq : r = s+2^k := by unfold s; omega
      obtain ⟨v,b,c,e,w,h⟩ := ih s (by omega)
      have pos : 0 < 2^k := by positivity
      refine ⟨?_,?_,?_,k*(4*2^k-2)+e,?_,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with z|z
        · subst d
          exact ⟨⟨k,rfl⟩,by rw [pow_succ]; omega⟩
        exact v.next d z
      · change 2^k + (chunks k s).sum = r
        omega
      · change 8*2^k-1 + cost (chunks k s) ≤ _
        omega
      · change (2^k)^(4*2^k-2) * volume (chunks k s) = _
        rw [w,←pow_mul,←pow_add]
      have x : k*(4*2^k-2)+k*2 = k*(4*2^k) := by
        rw [← Nat.mul_add]; congr 1; omega
      nlinarith only [h,p,x,congrArg (fun z => k*z) eq]

end BD
