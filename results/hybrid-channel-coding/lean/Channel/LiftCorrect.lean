import Channel.LiftMachine

/-! Every source point is good against the entire closed noise ball.
The real program is Borel also on arbitrary nonphysical readings. -/
namespace Channel.Unroll
open Presentation.Mesh Finset Arithmetic Fold

variable {r h n b j Q u M : ℕ} {a L δ ε p : ℝ} {x : Vec r} {y : Vec (r+h)}

theorem Setup.sound (q : Setup r h b Q a L δ) (z : 0 < n) (f : 1 ≤ n*ε) :
    Sound (device n r h b Q (cycles n (δ/a)) a δ) L ε δ 0 := by
  refine ⟨by decide,?_,?_,Unroll.tag_borel _ _ _ _ _ _ _ _,Unroll.read_borel _ _ _ _ _ _ _ _,
    ?_,?_,?_⟩
  · intro _ x _
    exact signal_cube _ _ _ _ _
  · intro t x y s _ _ a g
    exact q.lip a g
  · intro _
    simp [device]
  · intro _ x v _ y w
    have e : Within δ (Fold.signal h b Q a x) y := w
    have g : (fun i => ⌊(n:ℝ)*x i⌋₊) = coarse n x := rfl
    have z' : (fun i => ⌊y i/δ⌋) = reading δ y := rfl
    simp only [device,g,z',real_branches]
    unfold restoreTag
    simp only [Equiv.symm_apply_apply,q.read n v e]
    exact bin_approx z f v
  intro x _
  simp [device]

theorem Setup.executes {l d e : ℚ} (q : Setup r h b Q l L d) (z : 0 < n)
    (f : 1 ≤ (n:ℚ)*e) :
    Executes (device n r h b Q (first n (d/l)) l d) e d 0 := by
  apply (Unroll.refines _ _ _ _ _ _ _ _).executes (L:=L)
  rw [← first_over,Rat.cast_div,Rat.cast_zero]
  exact q.sound z (by exact_mod_cast f)

end Channel.Unroll
