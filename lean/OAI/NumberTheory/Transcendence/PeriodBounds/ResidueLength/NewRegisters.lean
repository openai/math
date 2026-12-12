module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.PrimePowers
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.GlobalShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ShiftCosts

/-!
# Assembling young wires
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RecenteringSystem

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT SurfaceEnergy
open scoped NNReal

variable [Digit]

section
variable (B : RecenteringSystem)
-- Port of Wrapping fields
structure NewRegisterAction where
  nil : unitR ⇝ B.young Unit
  map_id (X : Type) [Alphabet X] : B.youngPerm (Equiv.refl X) = idG
  map_symm {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) :
    B.youngPerm e.symm = invG (B.youngPerm e)
  map_trans {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] (e : X ≃ Y) (f : Y ≃ Z) :
    B.youngPerm (e.trans f) = B.youngPerm e ⨟ B.youngPerm f
  map_par {X Y Z W : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] [Alphabet W]
    (e : X ≃ Z) (f : Y ≃ W) :
    B.youngZip X Y ⨟ B.youngPerm (e.prodCongr f) = B.youngPerm e ⨷ B.youngPerm f ⨟ B.youngZip Z W
  map_swap (X Y : Type) [Alphabet X] [Alphabet Y] :
    B.youngZip X Y ⨟ B.youngPerm (Equiv.prodComm X Y) = swapG ⨟ B.youngZip Y X
  map_assoc (X Y Z : Type) [Alphabet X] [Alphabet Y] [Alphabet Z] :
    B.youngZip X Y ⨷ idG ⨟ B.youngZip (X × Y) Z ⨟ B.youngPerm (Equiv.prodAssoc X Y Z) =
      assocG ⨟ idG ⨷ B.youngZip Y Z ⨟ B.youngZip X (Y × Z)
  map_left (X : Type) [Alphabet X] :
    nil ⨷ idG ⨟ B.youngZip Unit X ⨟ B.youngPerm (Equiv.punitProd X) = leftG
  map_right (X : Type) [Alphabet X] :
    idG ⨷ nil ⨟ B.youngZip X Unit ⨟ B.youngPerm (Equiv.prodPUnit X) = rightG
  map_shuttle (X Y : Type) [Alphabet X] [Alphabet Y] :
    B.youngZip X Y ⨷ idG ⨟ B.youngZip (X × Y) Y ⨟ B.youngPerm (shuttle X Y) =
      shuttle (B.young X) (B.young Y) ⨟ B.youngZip X Y ⨷ idG ⨟ B.youngZip (X × Y) Y

end

variable {B : RecenteringSystem}

def NewRegisterAction.strap (p : B.NewRegisterAction) : Wrap B.Reg where
  obj := B.young
  map := B.youngPerm
  zip := B.youngZip
  nil := p.nil
  map_id := p.map_id
  map_symm := p.map_symm
  map_trans := p.map_trans
  map_par := p.map_par
  map_swap := p.map_swap
  map_assoc := p.map_assoc
  map_left := p.map_left
  map_right := p.map_right
  map_shuttle := p.map_shuttle

namespace Mount

variable {A : Arena} [Arena.Facts] (m : B.Mount A) (p : B.NewRegisterAction)
  [∀ R, DiskSpace (B.Late R)]

def glow : Glow A where
  S := p.strap.St B.Late
  alphabet := Wrap.St.ok
  tile X _ t := ⟨B.gold X t.toNNReal⟩
  record x := ⟨m.post x⟩
  run_tile e _ _ := Wrap.St.ext (m.run_gold e _)
  dist_record hx hy := m.iso (t := ⟨_,hx.ordered⟩) hx hy
  record_pack {X Y} _ _ _ _ {T x y} hx hy := by
    let t : ℝ≥0 := ⟨_,hx.ordered⟩
    have h := m.send_pack t x y
    rw [m.send_caps (t := t) (hx.pack hy), m.send_caps (t := t) hx, m.send_caps (t := t) hy] at h
    exact Wrap.St.ext h
  record_anchor X _ _ {t} ht := Wrap.St.ext (by
    have e := m.warms X t.toNNReal
    rw [Real.coe_toNNReal t ht] at e
    exact e)
  record_wCenter f hf u hu := Wrap.St.ext <|
    m.centers (t := ⟨_,(hf 1).ordered⟩) f hf (Wrap.toLoop u) (fun z => by
      have h := congrArg (p.strap.valEquiv B.Late _) (hu z)
      exact h)
  run_estimate hx hy f := by
    let t : ℝ≥0 := ⟨_,hx.ordered⟩
    have h := m.send_estimate f hx.lower hy.lower t
    rw [m.send_caps (t := t) hx, m.send_caps (t := t) hy] at h
    exact h

open SurfaceMetric

variable [∀ R, Nonempty (B.Late R)] [∀ R, PureSpace (B.Late R)] [Spring.{1,1}]

abbrev unclip (X : Type) [Alphabet X] (x : (m.glow p) X) : B.Late (B.young X) :=
  p.strap.valEquiv B.Late X x

omit [Arena.Facts] [∀ R, Nonempty (B.Late R)] in
lemma pure_old (m : B.Mount A) (X : Type) [Alphabet X] : PureSpace (A X) :=
  Spring.pure m.wMap_put zero_lt_one fun x y => by rw [m.dist_put, one_mul]

omit [∀ R, Nonempty (B.Late R)] in
lemma pure_young (X : Type) [Alphabet X] : PureSpace ((m.glow p) X) := by
  have h : WMap (m.unclip p X) := Wrap.wMap_val
  exact Spring.pure h zero_lt_one fun _ _ => (one_mul _).symm

lemma fee_unclip {X : Type} [Alphabet X]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P)
    (a : ι → (m.glow p) X) :
    fee P (fun i => m.unclip p X (a i)) = fee P a := by
  have h : WMap (m.unclip p X) := Wrap.wMap_val
  have := m.pure_young p X
  have : Nonempty ((m.glow p) X) := ⟨(m.glow p).tile X 0⟩
  exact toll hp h (Isometry.of_dist_eq fun _ _ => rfl) a

def stream [Charge.{1}] [SweepEstimates.{0,1}] : (m.glow p).Stream where
  fisc := {
    old := m.pure_old
    young := m.pure_young p
    fee_record := by
      intro X _ _ _ _ _ _ _ _ _ _ hp a T ht ha
      rw [← m.fee_unclip p hp]
      have := m.pure_old X
      exact m.fee_post hp a (t := ⟨_,ht⟩) ha
  }
  send t x := ⟨m.send t x⟩
  contr t x y := m.send_dist_le t x y
  eq_record hx := Wrap.St.ext (m.send_caps hx)
  send_pack t x y := Wrap.St.ext (m.send_pack t x y)
  send_run f t x := Wrap.St.ext (m.send_run f t x)
  estimate f _ _ hx hy t := m.send_estimate f hx hy t
  fee_send_le := by
    intro X _ _ _ _ _ _ _ _ _ _ hp t a
    have := m.pure_old X
    exact (m.fee_unclip p hp (fun i => ⟨m.send t (a i)⟩)).symm.le.trans (m.fee_send hp a t)

end Mount

end OAI.NumberTheory.Transcendence.PeriodBounds.RecenteringSystem
