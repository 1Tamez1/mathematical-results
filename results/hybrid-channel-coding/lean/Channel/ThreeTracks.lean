import Channel.ThreeRows

/-! Disjoint tracks of a three-dimensional realization of K₃,₃.
The point set is used with a common translation in higher dimensions. -/
namespace Channel.Planar
open Presentation.Mesh
noncomputable section

variable {n r s t : ℕ} {a : ℝ} {i j k l : Fin 3}

def ramp (n d s : ℕ) : ℝ := ((min (s-d) n : ℕ):ℝ)/n

lemma ramp_range (n d s : ℕ) : 0 ≤ ramp n d s ∧ ramp n d s ≤ 1 :=
  ⟨by unfold ramp; positivity,div_le_one_of_le₀ (by exact_mod_cast min_le_right _ _) (by positivity)⟩

lemma ramp_start {d : ℕ} (e : s ≤ d) : ramp n d s = 0 := by
  simp [ramp,Nat.sub_eq_zero_of_le e]

lemma ramp_end {d : ℕ} (p : 0 < n) (e : d+n ≤ s) : ramp n d s = 1 := by
  rw [ramp,min_eq_right (by omega),div_self (by positivity)]

lemma ramp_step (p : 0 < n) (d s : ℕ) :
    ramp n d s ≤ ramp n d (s+1) ∧ ramp n d (s+1) ≤ ramp n d s + 1/n := by
  have v : (0:ℝ) < n := by exact_mod_cast p
  rw [ramp,ramp,← add_div,div_le_div_iff_of_pos_right v,div_le_div_iff_of_pos_right v]
  exact ⟨by exact_mod_cast (show min (s-d) n ≤ min (s+1-d) n by omega),
    by exact_mod_cast (show min (s+1-d) n ≤ min (s-d) n+1 by omega)⟩

def site (r n : ℕ) (a : ℝ) (i j : Fin 3) (s : ℕ) : Vec r := fun v =>
  if v.val = 0 then a*i.val*(1-ramp n (2*n) s)
  else if v.val = 1 then a*j.val*ramp n 0 s
  else if v.val = 2 then a*ramp n n s else 0

lemma start (r n : ℕ) (a : ℝ) (i j : Fin 3) : site r n a i j 0 = site r n a i 0 0 := by
  funext v
  simp [site,ramp]

lemma finish (r : ℕ) (a : ℝ) (i j : Fin 3) (p : 0 < n) :
    site r n a i j (3*n) = site r n a 0 j (3*n) := by
  funext v
  simp [site,ramp_end (d:=2*n) (s:=3*n) p (by omega)]

lemma weight (u : 0 ≤ a) (i : Fin 3) : 0 ≤ a*i.val ∧ a*i.val ≤ 2*a := by
  have v : (i.val:ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  exact ⟨by positivity,by nlinarith⟩

lemma site_range (r n s : ℕ) (u : 0 ≤ a) (i j : Fin 3) (v : Fin r) :
    0 ≤ site r n a i j s v ∧ site r n a i j s v ≤ 2*a := by
  obtain ⟨x,y⟩ := ramp_range n (2*n) s
  obtain ⟨e,g⟩ := ramp_range n 0 s
  obtain ⟨b,c⟩ := ramp_range n n s
  unfold site
  split
  · exact ⟨mul_nonneg (weight u i).1 (by linarith),
      (mul_le_of_le_one_right (weight u i).1 (by linarith)).trans (weight u i).2⟩
  split
  · exact ⟨mul_nonneg (weight u j).1 e,(mul_le_of_le_one_right (weight u j).1 g).trans (weight u j).2⟩
  split
  · exact ⟨mul_nonneg u b,(mul_le_of_le_one_right u c).trans (by linarith)⟩
  exact ⟨le_rfl,by positivity⟩

lemma increment {b : ℝ} (p : 0 < n) (s d : ℕ) (v : 0 ≤ b) (h : b ≤ 2*a) :
    b*ramp n d s ≤ b*ramp n d (s+1) ∧
    b*ramp n d (s+1) ≤ b*ramp n d s + 2*a/n := by
  obtain ⟨x,y⟩ := ramp_step p d s
  refine ⟨mul_le_mul_of_nonneg_left x v,?_⟩
  have g := mul_le_mul_of_nonneg_left y v
  rw [mul_add,mul_one_div] at g
  exact g.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity)))

lemma site_step (r s : ℕ) (u : 0 ≤ a) (p : 0 < n) (i j : Fin 3) :
    Within (2*a/n) (site r n a i j s) (site r n a i j (s+1)) := by
  have e := increment p s (2*n) (weight u i).1 (weight u i).2
  have g := increment p s 0 (weight u j).1 (weight u j).2
  have t := increment (a:=a) p s n u (by linarith)
  have f : 0 ≤ 2*a/n := by positivity
  intro v
  simp only [site]
  split_ifs <;> constructor <;> linarith [e.1,e.2,g.1,g.2,t.1,t.2]

lemma apart (u : 0 < a) (e : i ≠ k) (v : a*i.val ≤ a*k.val + 2*(a/3))
    (h : a*k.val ≤ a*i.val + 2*(a/3)) : False := by
  have z : i.val ≠ k.val := fun f => e (Fin.ext f)
  rcases lt_or_gt_of_ne z with w|w
  · have g : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast w
    linarith [mul_le_mul_of_nonneg_left g u.le]
  have g : (k.val:ℝ)+1 ≤ i.val := by exact_mod_cast w
  linarith [mul_le_mul_of_nonneg_left g u.le]

theorem separated (rpos : 3 ≤ r) (u : 0 < a) (p : 0 < n) (w : i ≠ k) (z : j ≠ l) :
    ¬ Within (2*(a/3)) (site r n a i j s) (site r n a k l t) := by
  intro h
  have x := h ⟨0,by omega⟩
  have y := h ⟨1,by omega⟩
  have q := h ⟨2,by omega⟩
  simp only [site,if_true,if_false,show ¬ (1:ℕ) = 0 by decide,
    show ¬ (2:ℕ) = 0 by decide,show ¬ (2:ℕ) = 1 by decide] at x y q
  by_cases b : s ≤ 2*n ∧ t ≤ 2*n
  · rw [ramp_start b.1,ramp_start b.2,sub_zero,mul_one,mul_one] at x
    exact apart u w x.1 x.2
  by_cases c : n ≤ s ∧ n ≤ t
  · rw [ramp_end (d:=0) (s:=s) p (by omega),ramp_end (d:=0) (s:=t) p (by omega),
      mul_one,mul_one] at y
    exact apart u z y.1 y.2
  rcases le_total s n with e|e
  · rw [ramp_start e,ramp_end (s:=t) (d:=n) p (by omega)] at q
    linarith [q.2]
  rw [ramp_start (s:=t) (d:=n) (by omega),ramp_end (s:=s) (d:=n) p (by omega)] at q
  linarith [q.1]

end
end Channel.Planar
