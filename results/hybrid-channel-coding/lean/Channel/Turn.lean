import Channel.SignedRadix
import Channel.FoldBudget

/-! The last mixed phase fits in a single interval. The other phases
can wind around their circles, with no tag to indicate the side. -/
namespace Channel.Roll
open Fold Presentation.Mesh Finset
noncomputable section

variable {r h n Q q : ℕ} {a L t δ ε : ℝ} {x y : Vec r}

lemma end_range (u : 0 < q) (b : (n+1)^r ≤ q) (v : Cube x) :
    0 ≤ mix n q (scale n x) ∧ mix n q (scale n x) ≤ 1 := by
  have p : 0 < (q:ℝ) := by exact_mod_cast u
  rw [mix]
  constructor
  · exact sum_nonneg (fun i _ => mul_nonneg (coeff_range n i.val u).1
      (mul_nonneg (Nat.cast_nonneg _) (v i).1))
  apply le_of_mul_le_mul_left _ p
  rw [mul_sum,mul_one]
  let d : Fin r → ℕ := fun _ => n
  have g : (radix n d:ℝ) ≤ q := by
    exact_mod_cast (radix_bound (q:=d) (n:=n) (fun _ => le_rfl)).le.trans b
  refine le_trans ?_ g
  rw [radix_sum,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc,coeff,mul_div_cancel₀ _ p.ne',Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast Nat.mod_le ((n+1)^i.val) q)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (v i).2)
    (mul_nonneg (Nat.cast_nonneg _) (v i).1) (by positivity)

lemma last (u : 0 < Q) (b : (n+1)^r ≤ Q^(h+1)) (v : Cube x) :
    0 ≤ phase (h+1) n Q n x (Fin.last (r+h)) ∧
    phase (h+1) n Q n x (Fin.last (r+h)) ≤ 1 := by
  rw [← Fin.natAdd_last (m:=h) (n:=r),phase,Fin.addCases_right,Fin.val_last]
  exact end_range (pow_pos u _) b v

lemma phase_speed (h n : ℕ) (u : 0 < Q) (p : 0 ≤ t) (v : Within t x y) :
    ∀ i, |phase h n Q n x i-phase h n Q n y i| ≤ ((r:ℝ)+1)*n*t := by
  have w (i) : |scale n x i - scale n y i| ≤ (n:ℝ)*t := by
    rw [scale,scale,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(v i).2],
      by linarith [(v i).1]⟩) (by positivity)
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [phase, Fin.addCases_left]
    exact (w i).trans (by linarith [show 0 ≤ (r:ℝ)*n*t by positivity])
  | right j =>
    simp only [phase,Fin.addCases_right]
    exact (mix_diff n (pow_pos u _) (by positivity) w).trans
      (by linarith [show 0 ≤ (n:ℝ)*t by positivity])

def mapCube (h n Q : ℕ) (x : Vec r) : Vec (r+h+1) :=
  wrap (phase (h+1) n Q n x)

structure Scheme (r h n Q : ℕ) (L δ ε : ℝ) : Prop where
  positive : 0 < n
  order : 0 < Q
  noise : 0 < δ
  capacity : (n+1)^r ≤ Q^(h+1)
  gap : (Q:ℝ)*((r+1:ℝ)*(8^(r+h)*(4*δ))) < 1
  speed : 3*((r+1:ℝ)*n) ≤ L
  fine : 8^(r+h)*(4*δ) ≤ (n:ℝ)*ε

variable (b : Scheme r h n Q L δ ε)
include b

lemma Scheme.bounded (v : Cube x) : Cube (mapCube h n Q x) :=
  wrap_range (last b.order b.capacity v)

lemma Scheme.lip (v : Cube x) (p : 0 ≤ t) (e : Within t x y) :
    Within (L*t) (mapCube h n Q x) (mapCube h n Q y) := by
  have d := wrap_lip (by positivity) (last b.order b.capacity v)
    (phase_speed (h+1) n b.order p e)
  intro i
  have a : |mapCube h n Q x i-mapCube h n Q y i| ≤ L*t :=
    (d i).trans (by linarith [mul_le_mul_of_nonneg_right b.speed p])
  obtain ⟨l,u⟩ := abs_le.mp a
  constructor <;> linarith

theorem Scheme.unfold (v : Cube x) (w : Cube y)
    (e : Similar (4*δ) (mapCube h n Q x) (mapCube h n Q y)) : Within ε x y := by
  have p := b.noise
  have z : ∀ i, |mapCube h n Q x i-mapCube h n Q y i| ≤ 4*δ := by
    intro i
    exact abs_le.mpr ⟨by linarith [(e i).2],by linarith [(e i).1]⟩
  have c := recover (by positivity) (last b.order b.capacity v) (last b.order b.capacity w) z
  have d (i) : |scale n x i-scale n y i| ≤ (n:ℝ) := by
    rw [scale,scale,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_of_le_one_right (by positivity)
    rw [abs_le]
    constructor <;> linarith [(v i).1,(v i).2,(w i).1,(w i).2]
  have g := strip b.order b.capacity (by positivity) b.gap d
    (fun i => by simpa only [phase,Fin.addCases_left] using c (i.castAdd (h+1)))
    (fun j => by simpa only [phase,Fin.addCases_right] using c (Fin.natAdd r j))
  intro i
  have f := (g i).trans b.fine
  rw [scale,scale,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at f
  obtain ⟨l,u⟩ := abs_le.mp (le_of_mul_le_mul_left f
    (show (0:ℝ) < n by exact_mod_cast b.positive))
  constructor <;> linarith

theorem Scheme.all : AllPoints r (r+h+1) L ε δ 1 := by
  let f := mapCube (r:=r) h n Q
  let g : Vec r → Fin 1 := fun _ => 0
  let C : RealCode r (r+h+1) 1 L := {
    analog := f, digital := g, bounded := b.bounded, lip := fun v _ => b.lip v
    decode := fun p y => chooseTable δ f g p (reading δ y) }
  refine ⟨C,⟨measurable_const,table_borel δ (chooseTable δ f g)⟩,fun x hx w hw => ?_⟩
  have t : ∃ y, candidates δ f g (g x) (reading δ w) y := ⟨x,hx,rfl,w,hw,rfl⟩
  obtain ⟨hy,_,w',s,q⟩ := Classical.choose_spec t
  have a := b.unfold hx hy (reading_matches b.noise
    (by linarith [b.noise] : 3*δ < 4*δ) hw s q.symm)
  simp only [C,chooseTable,dif_pos t]
  exact a

end
end Channel.Roll
