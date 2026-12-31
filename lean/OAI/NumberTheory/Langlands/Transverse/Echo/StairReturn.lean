module

public import OAI.NumberTheory.Langlands.Transverse.Echo
public import OAI.NumberTheory.Langlands.Transverse.StairRec

/-!
# Stairs from echo
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open Filter

namespace Echo

variable (E : Echo r) {X Y : C}
    {W V B : ℕ → C} {W' V' B' : E.I → C}

lemma steps {w : E.Frame W W'} {v : E.Frame V V'} (b : E.Frame B B')
    {g g'} (hg : E.Link (E.mul (E.diag X) w) (E.mul (E.diag Y) w) g g')
    {f f'} (hf : E.Link (E.mul (E.diag X) v) (E.mul (E.diag Y) v) f f')
    {k : ℕ} (h : ∀ᶠ n in atTop, Steps (g n) (f n) k (B n)) :
    ∀ᶠ i in E.u, Steps (g' i) (f' i) k (B' i) := by
  choose! s q diag off using (fun n (hn : Steps (g n) (f n) k (B n)) => hn)
  let x := E.diag X
  let y := E.diag Y
  choose s' hs using (fun a => E.arrow (E.mul v b) w (fun n => s n a))
  choose q' hq using
    (fun a => E.arrow (E.mul y w) (E.mul (E.mul y v) b) (fun n => q n a))
  have cell (a c : Fin k) :=
    E.seq (E.assoc x v b) (E.seq (E.tensor (E.ident x) (hs a)) (E.seq hg (hq c)))
  have hd (a : Fin k) :=
    E.equal (cell a a) (E.tensor hf (E.ident b)) (h.mono fun n hn => diag n hn a)
  have ho (p : {p : Fin k × Fin k // p.1 < p.2}) :=
    E.equal (cell p.val.1 p.val.2) (E.zero _ _) (h.mono fun n hn => off n hn _ _ p.property)
  filter_upwards [eventually_countable_forall.mpr hd, eventually_countable_forall.mpr ho]
    with i hdi hoi
  exact ⟨fun a => s' a i, fun c => q' c i, hdi, fun a c hac => hoi ⟨(a,c),hac⟩⟩

include E in
theorem stairs (hw : Weighting r) : Stairs r := by
  intro X Y B hb k
  choose p hp using (stairs_finite hw hb k)
  choose W w hW using (fun n => E.battery (fun m => (p m n).batt) (fun m => (p m n).one))
  choose g hg using
    (fun n => E.arrow (E.mul (E.diag X) (w n)) (E.mul (E.diag Y) (w n)) (fun m => (p m n).f))
  have hl (n : ℕ) : ∀ᶠ i in E.u, Steps (g n i) (g (n+1) i) (n+1) (B n) :=
    E.steps (E.diag (B n)) (hg n) (hg (n+1)) ((eventually_gt_atTop n).mono
      fun m hm => (hp m n hm).1)
  have hr (n : ℕ) : ∀ᶠ i in E.u, Steps (g n i) (k n) n (W (n+1) i) :=
    E.steps (w (n+1)) (hg n) (E.pair (k n)) ((eventually_gt_atTop n).mono
      fun m hm => (hp m n hm).2)
  obtain ⟨i,hi⟩ := (eventually_countable_forall.mpr fun n =>
    (hW n).and ((hl n).and (hr n))).exists
  exact ⟨fun n => ⟨_,g n i,(hi n).1⟩, fun n => (hi n).2⟩

end Echo
end OAI.NumberTheory.Langlands.Transverse
