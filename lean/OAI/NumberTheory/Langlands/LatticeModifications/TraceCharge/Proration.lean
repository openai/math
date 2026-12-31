module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.API
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Slits

/-! # Slit calibration on quests -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission _root_.CategoryTheory
set_option autoImplicit false


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}]

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union KH
variable {P : Pulp W} {I ι : Type} [Fintype ι]
  {s : Foyer P I} {o : ι → Ribbon P.out S}
  {c : Seal.Mode}

/-- The price of any slit record scales with slit width. -/
lemma slit_rune (q : s.Quest o) (hc : c.up)
    {z} (hz : s.Takes (c := c) z)
    (bound : Calm (C := (s.V c).C.triCat) z)
    {x : s.seed} {y} (hy : 0 ≤ y)
    {A} {f : A ⟶ s.ord c x}
    (full : s.Rune (Finset.univ.sup o) c x y s.H f)
    {d} (hd : d ∈ Set.Ioc 0 s.H)
    {X} {g : X ⟶ s.ord c x}
    (slit : s.Rune (Finset.univ.sup o) c x y d g) :
    (s.H : ℂ) * z X = (d : ℂ) * z A := by
  rcases hd.2.eq_or_lt with e|lt
  · subst d
    obtain ⟨i,-⟩ := q.same slit full
    rw [hz.iso i]
  apply slits (C := (s.V c).C.triCat)
    (fun t X => ∃ g : X ⟶ s.ord c x, s.Rune (Finset.univ.sup o) c x y t g)
    (fun _ => q.record_exists hc x hy)
    ?_ hz bound ⟨f,full⟩ hd.1 lt ⟨g,slit⟩
  rintro _ _ _ _ _ hd₁ hd₂ add ⟨_,r₁⟩ ⟨_,r₂⟩ ⟨_,r₃⟩
  exact q.add hy hd₁ hd₂ add r₁ r₂ r₃

lemma slit_price (q : s.Quest o) (hc : c.up)
    {z} (hz : s.Takes (c := c) z)
    (bound : Calm (C := (s.V c).C.triCat) z)
    {x x' : s.seed} (hx : Oriel.Ordinary x) (hx' : Oriel.Ordinary x')
    (same : x.1.val.width = x'.1.val.width)
    {y} (hy : 0 ≤ y) {d} (hd : d ∈ Set.Ioc 0 s.H)
    {X X'} {g : X ⟶ s.ord c x} {g' : X' ⟶ s.ord c x'}
    (slit : s.Rune (Finset.univ.sup o) c x y d g)
    (base : s.Rune (Finset.univ.sup o) c x' 0 d g') :
    (s.H : ℂ) * (z X - z X') = (d : ℂ) * ∑ i, s.bonus c x (o i) y z := by
  obtain ⟨A,_,full⟩ := q.record_full hc x hy
  obtain ⟨A',_,full'⟩ := q.record_full hc x' le_rfl
  rw [← q.price' hc hz hx hx' same hy full full', mul_sub, mul_sub,
    slit_rune q hc hz bound hy full hd slit,
    slit_rune q hc hz bound le_rfl full' hd base]

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

