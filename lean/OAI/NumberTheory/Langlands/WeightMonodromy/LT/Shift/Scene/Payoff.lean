module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Scene.Quote

/-!
# Rounding costs on a far edge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

set_option autoImplicit false

open Real _root_.Filter Topology _root_.NumberField Incidence Incidence.Packets Packets.Smooth

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace Scene

variable (x : Scene E K)

namespace Quote

variable {x} {T : ℝ} (p : x.Quote T)

def cut : ℤ := p.c.offer.cut p.y
def play := p.c.offer.play x.t p.y p.q
def stamp (j) := actionRow p.c.i (x.t p.q) j
def signal := p.c.nib.received p.play

def dust := (p.cut : ℝ) - p.c.stake p.y

def error (j) := (x.walk T).steps * p.signal j -
  x.vol * p.c.offer.act x.t p.c.nib p.q p.z j

theorem play_bound : house (p.play:E) ≤ |(p.cut:ℝ)| * house (x.t p.q:E) := by
  change house ((algebraMap (𝓞 E) E) (p.cut • x.t p.q)) ≤ _
  rw [map_zsmul, zsmul_eq_mul]
  exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (by simp) (house_nonneg _))

theorem signal_eq (j) : p.signal j = p.cut * p.stamp j / x.u T := by
  change actionRow p.c.i (p.cut • x.t p.q) j / x.u T = _
  rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, stamp]

theorem stake_eq : (x.walk T).steps * p.c.stake p.y / x.u T =
    x.vol * p.ask * p.c.factor := by
  have pos : (0:ℝ) < (x.walk T).steps := by exact_mod_cast x.steps_pos T
  rw [Crux.stake, mul_div_cancel₀ _ pos.ne', mul_div_cancel_right₀ _ (x.u_pos T).ne']
  rfl

theorem error_eq (j) :
    p.error j = ((x.walk T).steps * p.dust / x.u T +
      x.vol * (p.ask - p.say) * p.c.factor) * p.stamp j := by
  rw [error, signal_eq, Offer.act, p.stack, dust]
  change _ - x.vol * (_ * p.stamp j) = _
  linear_combination (p.stamp j) * p.stake_eq

structure Paid : Prop where
  size : house (p.play:E) ≤ (x.walk T).size
  read (j) : |p.signal j| ≤ (x.walk T).read
  snap (j) : |p.error j| ≤ (x.walk T).error / 2

variable {I : Type} (s : Horizon I) (f : ∀ i, x.Quote (s.T i))

theorem stamp_up (j) : s.Up x.α (fun i => (f i).stamp j) :=
  (((house_up s f).mul_const (house (basis E j:E))).const_mul (axisFactor E)).bound
    (Eventually.of_forall fun _ => action_val ..)

theorem dust_up : s.Up 0 (fun i => (f i).dust) :=
  (s.const 1).bound (Eventually.of_forall fun i => fl ((f i).c.stake _))

theorem cut_up : s.Up (7/2 - 19*x.P.β) (fun i => (f i).cut) := by
  have ask := ((ask_up s f).const_mul x.vol).mul (Crux.factor_rate s (fun i => (f i).c))
  have h₁ : s.Up (7/2 - 19*x.P.β) (fun i => (f i).c.stake (f i).y) :=
    ((ask.mul (x.u_rate s).up).div (x.steps_rate s)).relax (by linarith)
  simpa only [dust, sub_add_cancel] using
    ((dust_up s f).relax (b := 7/2 - 19*x.P.β) (by linarith only [x.P.tiny])).add h₁

theorem error_up (j) : s.Up (-1/2) (fun i => (f i).error j) := by
  have a := (((x.steps_rate s).up.mul (dust_up s f)).div (x.u_rate s)).relax
    (b := -1/2 - x.α) (by linarith)
  have b := (((mismatch s f).const_mul x.vol).mul
    (Crux.factor_rate s (fun i => (f i).c))).relax
      (b := -1/2 - x.α) (by linarith only [x.P.β_pos])
  simpa only [sub_add_cancel, error_eq] using (a.add b).mul (stamp_up s f j)

theorem paid : ∀ᶠ i in s.F, (f i).Paid := by
  have h := cut_up s f
  have a := (h.abs.mul (house_up s f)).le (x.size_rate s) (by linarith only [x.P.β_pos])
  have b (j) := ((h.mul (stamp_up s f j)).div (x.u_rate s)).lt
    (x.read_rate s) (by linarith only [x.P.β_pos])
  have c (j) := (error_up s f j).lt (x.half_error_rate s) (by linarith only [x.P.tiny])
  filter_upwards [a, eventually_all.mpr b, eventually_all.mpr c] with i a b c
  exact ⟨(f i).play_bound.trans a, fun j => by rw [signal_eq]; exact (b j).le, fun j => (c j).le⟩

end Quote

theorem wins :
    ∀ᶠ T in atTop, ∀ c : x.Crux T,
      c.offer.Wins x.t c.nib x.P.η x.μ T (x.walk T) := by
  have h : ∀ᶠ T in atTop, ∀ p : x.Quote T, p.Paid := by
    apply Horizon.each
    exact fun s f => Quote.paid s f
  filter_upwards [h, x.bias] with T h bias
  intro c
  exact {
    window := fun q => (c.full q).mp
    free := c.free
    aim := c.aim
    size := fun hd => (h ⟨c,_,_,_,hd⟩).size
    read := fun hd => (h ⟨c,_,_,_,hd⟩).read
    snap := fun hd => (h ⟨c,_,_,_,hd⟩).snap
    bias := bias c }

end Scene
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
