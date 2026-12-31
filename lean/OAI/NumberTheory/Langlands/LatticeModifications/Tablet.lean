module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.Mates
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition

/-! The same dye book on cells. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab AG

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

namespace Diadem.Header

variable {h : D.Opens} (t : D.Header h)
variable {σ τ : Type} (paint : (σ → ℝ) →ₗ[ℝ] g.Palette)

open Classical in
def edition : D.A.Edition σ where
  ok := t.On
  price X := (if hx : t.On X then (t.color X hx).price else 0).comp paint

theorem edition_price {O} (X : D.A.Cell O) (hx : t.On X) (w) :
    (t.edition paint).price X w = (t.color X hx).price (paint w) := by
  simp [edition, hx]

theorem left [Finite τ] (d : Dial (g.shape g.base) τ)
    (m : (τ → ℚ) →ₗ[ℚ] σ → ℚ)
    (nonneg : ∀ {x}, 0 ≤ x → 0 ≤ rx m x)
    (lit : ∀ {x}, x ≠ 0 → rx m x ≠ 0)
    (eq : ∀ x, paint (rx m x) = g.strip g.base ((g.width _).symm (d.width x))) :
    (D.A.chamber d).Into (t.edition paint) m where
  nonneg := nonneg
  lit _ := lit
  eq {O X} _ hx w := by
    rw [edition_price _ _ _ hx, eq, ← Rise.Dye.strip_def, Rise.Dye.strip_base]
    rfl

theorem valid_edition (b : D.A.Body) (v : t.Valid)
    (hne : Nonempty σ) (bright : ∀ w, 0 < w → g.Bright (paint w))
    [Finite τ] {d : Dial (g.shape g.base) τ} (hd : (D.A.chamber d).Valid)
    {m} (left : (D.A.chamber d).Into (t.edition paint) m) :
    (t.edition paint).Valid where
  nonempty := hne
  up hx f := Ordnance.Heat.On.next hx f
  pull {O P X Y} f hx w := by
    change t.On X at hx
    rw [edition_price _ _ _ hx, edition_price _ _ _ (hx.next f), pull_color b v hx f,
      Rise.Dye.pull_price]
    · rfl
    · exact_mod_cast le_trans b.high X.high
  weak {O X} hx w hw := by
    rcases hw.eq_or_lt with rfl|pos
    · rw [map_zero]; exact zero_mem _
    rw [edition_price _ _ _ hx]
    exact (valid_color b v hx).weak (bright w pos)
  mounts hx := left.mounts trivial hx (hd.mounts trivial)

end Diadem.Header

namespace Crown.Aligned
variable {k} {t : D.Header k.opens} {σ : Type}

theorem chart (a : k.Aligned t) (paint : (σ → ℝ) →ₗ[ℝ] g.Palette) :
    (t.edition paint).chart = k.chart paint := by
  classical
  apply (show ∀ x y : D.A.ChartBook σ,
    x.ok = y.ok → x.price = y.price → x = y from by
      rintro ⟨_,_⟩ ⟨_,_⟩
      simp +contextual)
  · exact funext fun X => propext (a.active X).symm
  · funext X
    by_cases hx : k.on X
    · simp [Ordnance.Edition.chart, Diadem.Header.edition, Crown.chart,
        (a.active X).mp hx, rate_on k X hx, price, a.color X hx]
    · simp [Ordnance.Edition.chart, Diadem.Header.edition, Crown.chart,
        mt (a.active X).mpr hx, rate, hx]

end Crown.Aligned
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Euler

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace FieldSetup.Scope.Quake

variable {l : S.Scope p} {q : l.Quake} (h : q.SoundWave) (d : Bool)
  {f g : Face} (s t : Schedule S.clock)

/-- Inclusion of chamber palette in the two-sided palette on one side. -/
theorem dyer_bank (fg : f ⊆ g) (side : ∀ i ∈ f, t.side i = d)
    (color : ∀ i ∈ f, s.color i = t.color i)
    (x) :
    q.dyer h g (t.paint g) (rx (f.extendTo g) x) =
      (q.rise h).strip (fun _ => d) (((q.rise h).width (fun _ => d)).symm
        (((q.bank d).dial (h.bank d) f (s.paint f)).width x)) := by
  let w := ((q.bank d).dial (h.bank d) f (s.paint f)).width
  let r := (q.rise h).width (fun _ => d)
  refine rxExtend_ext fg (((q.rise h).strip (fun _ => d)).comp (r.symm.toLinearMap.comp w))
    (q.dyer h g (t.paint g)) ?_ x
  intro i
  ext e j
  obtain ⟨j,rfl⟩ := ((q.rise h).panel (fun _ => d)).surjective j
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Rise.strip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change (q.rise h).pane e (t.paint g _) _ =
    if d = e then r (r.symm _) j else _
  rw [paint_one, Rise.pane_ink]
  simp only [side i i.2, r.apply_symm_apply, ← color i i.2]
  unfold w; rw [dial_axis]
  by_cases z : d = e
  · rw [ite_eq_left z, ite_eq_left z.symm]; rfl
  · rw [ite_eq_right z, ite_eq_right (Ne.symm z)]; rfl

end FieldSetup.Scope.Quake
end OAI.NumberTheory.Langlands.LatticeModifications
