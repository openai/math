module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Headset
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Returns

/-!
Aggregate the annual wires in stereo.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}


section

open bipro

variable {D : Ac.{0}} (F : AF D D) {J : Type}

def splice [Finite J] {X : J → D} {A} (f : ∀ j, Mor A (F (X j))) :
    Mor A (F (bipro X)) :=
  lift f ≫ₐ (F.biproIso X).inv

lemma splice_natural [Finite J] {X Y : J → D} {A C}
    (f : ∀ j, Mor A (F (X j))) (g : ∀ j, Mor C (F (Y j)))
    (a : Mor A C) (b : ∀ j, Mor (X j) (Y j))
    (h : ∀ j, a ≫ₐ g j = f j ≫ₐ F.map (b j)) :
    a ≫ₐ splice F g = splice F f ≫ₐ F.map (bipro.map b) := by
  apply (F.biproIso Y).hom_isIso.cancel_right.mp
  simp only [splice,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid,F.biproIso_natural,IsoA.inv_hom_seq]
  apply ext_in; simpa

lemma splice_pull [Fintype J] [Abel D] {X : J → D} {A}
    (f : ∀ j, Mor A (F (X j))) (P : ∀ j, Sb (X j)) :
    (splice F f).pull (F.sub (Sb.prodPi P)) =
      Finset.univ.inf fun j => (f j).pull (F.sub (P j)) := by
  rw [splice,Mor.seq_pull,← IsoA.push_eq_pull,F.sub_prodPi]
  apply eq_of_forall_le_iff
  simp only [← Mor.push_le_iff,Sb.le_prodPi_iff,← Mor.seq_push,Finset.le_inf_iff]
  simp

end


namespace Ticket

variable (t : Ticket o) (p q : Poster x w) (i : v.Years)

abbrev output := t.R i (o.P.spectrum.obj (t.playbill p).box i)

def stereo : Mor (t.input p i) (t.output p i) :=
  splice (t.R i) (t.line p i)

lemma stereo_routes (m : MX B p.notice.box q.notice.box) :
    (t.L i).map (o.till.map m i.2) ≫ₐ t.stereo q i =
      t.stereo p i ≫ₐ (t.R i).map (o.P.spectrum.map (t.pack p q m) i) :=
  splice_natural (t.R i) _ _ _
    ((t.pack p q m).glow o.P.spectrum.lamp i)
    (fun k => t.routes p i k q m)

lemma stereo_pull (c : Bool) :
    (t.stereo p i).pull ((t.R i).sub (o.P.spectrum.room (t.playbill p) c i)) =
      t.kernel p i c := by
  let := Fintype.ofFinite (v.machine.Mask i)
  exact splice_pull (t.R i) (t.line p i) (o.P.spectrum.cell (t.playbill p) c i)

lemma harmless [Serre.Available.{0}] (hp : p.Pure) :
    Tendsto (t.need p) v.st.U.f (𝓝 0) ∧
    Tendsto (t.waste p) v.st.U.f (𝓝 0) := by
  inhabit v.Pick
  obtain ⟨b,hb,hw⟩ := hp
  exact t.negligible p b hb hw ((t.houseRules p).individual default).auth

end Ticket

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
