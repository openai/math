module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare

/-!
# Salon geometry from the frame fare
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Locker

open Filigree Wall Supply KH Filter Moray Gild
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {c : (g.shape g.base).Center}
  [HaveLocale]

private lemma plain (k : c.Chronicle) :
    (plainLounge g c k.market).Ready :=
  PlainFormula.ready ⟨(),rfl⟩

lemma menu_of_fare (fare : Fare g) (ord : g.Ordinary) (por : (l.setting Unit).Portrait) :
    Menu g where
  bare c := by
    obtain ⟨Y,hY,ad⟩ := fare.bare c
    exact ⟨Y,fun k tour _ ready => Salon.stock (mist_tube g c) ord tour ready
      (plain k) hY (ad k.market)⟩
  radial c a := by
    obtain ⟨Y,hY,ad⟩ := fare.radial c a
    exact ⟨Y,fun k tour _ ready =>
      ⟨Salon.stock (mist_tube g c) ord tour ready
        (plain k) hY (ad k.market).admits, ad k.market⟩⟩
  marker c s prop := by
    obtain ⟨Y,hY,ad⟩ := fare.marker c s (paint l.field) 1 prop
    refine ⟨Y, fun j tour _ ready => ?_⟩
    have formula : MarkedFormula g c j.flare.toBrocade s (paint l.field) 1 :=
      fun k => ⟨k, fun _ => rfl⟩
    exact Salon.stock (mist_showplace g c s (paint l.field) 1) ord tour ready
      (formula.ready por) hY (ad j.flare.toBrocade)

lemma plain_of_fare (fare : Fare g) (ord : g.Ordinary) (k : c.Chronicle)
    {r} (ready : k.market.Ready r) (tip : k.form.Tips c.tileDim) :
    ∃ Y, (box k Y).Valid r := by
  obtain ⟨Y,hY,ad⟩ := fare.bare c
  refine ⟨Y,ord,plain k,ready,fun x => ?_, hY, ad k.market⟩
  have lo : c.tileDim < (g.shape g.base).dim := by
    rw [c.dim_split]
    exact lt_add_of_pos_left _ c.pos
  have h := tip (List.replicate (g.shape g.base).dim (g.cloth x)) (by simpa using lo) []
  change k.form.vol (g.cloth x, 0) = _
  simp only [List.map_replicate, List.append_nil] at h
  rw [StencilForm.vol, h, zero_div]

end OAI.NumberTheory.Langlands.LatticeModifications.Locker
