import Channel.SeedRoot

/-! A public seed is written with j digits. The bank chosen at each
input axis is the integer evaluation of those digits. Any j bank
values determine the seed, without selecting a field or searching for a code. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j : ℕ} {R K Y L ε δ p : ℝ}

def banks (r j P : ℕ) := width r j (radixSize j P)

lemma banks_pos (r j P : ℕ) : 0 < banks r j P :=
  width_pos _ _ (radix_pos _ _)

def route (r j : ℕ) (t : Fin P) : Bank (banks r j P) r :=
  fun i => ⟨Evaluation.sample (radixSize j P) j t.val (i.val+1),
    small j i t.val (radix_pos _ _)⟩

lemma route_unique (v : 0 < j) {t u : Fin P}
    {V : Finset (Fin r)} (f : j ≤ V.card)
    (a : ∀ i ∈ V, route r j t i = route r j u i) : t = u := by
  have b := (radix_spec v t.pos).1
  apply Fin.ext
  exact recover (B:=radixSize j P) V f
    ((Nat.div_eq_of_lt (t.isLt.trans_le b)).trans (Nat.div_eq_of_lt (u.isLt.trans_le b)).symm)
    (fun i h => congrArg Fin.val (a i h))

theorem route_inj (v : 0 < j) (g : j ≤ r) :
    Function.Injective (route (P:=P) r j) := by
  intro t u e
  apply route_unique v (V:=univ) (by simpa using g)
  exact fun i _ => congrFun e i

theorem route_spread (v : 0 < j) :
    spread j (univ.image (route (P:=P) r j)) := by
  intro a ha b hb
  obtain ⟨t,_,rfl⟩ := mem_image.mp ha
  obtain ⟨u,_,rfl⟩ := mem_image.mp hb
  rintro ⟨V,h,j⟩
  rw [route_unique v ((mem_powersetCard.mp h).2.ge) j]

open scoped Classical

theorem route_count (v : 0 < j) (g : j ≤ r) (P n k : ℕ) (x : Vec r) :
    (univ.filter (fun t : Fin P => j ≤ (busy n k (route r j t) x).card)).card ≤ r.choose j := by
  refine le_trans (card_le_card_of_injOn (route r j) ?_ (route_inj v g).injOn)
    (spread_count (route_spread v) n k x)
  intro t e
  exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ t),mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp e).2⟩⟩

end Channel.Arithmetic
