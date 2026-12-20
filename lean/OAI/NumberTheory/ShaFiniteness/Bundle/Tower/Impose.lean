module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Lat

/-!
# Lattice pullback intersections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Tower.Lat
open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.ShaFiniteness.Tower

set_option synthInstance.maxSize 4096

variable {H : Stage} {M : H.Motion} {T S : Tower M}

/-- Impose an additional condition on a lattice. -/
def impose (L : T.Lat) (f : T ⟶ₜ S) (K : S.Lat) : T.Lat where
  sg := L.sg ⊓ K.sg.comap f.toAdd
  adm a b :=
    (L.adm.project (((K.adm.reads K.lower.choose_spec).pre f.safe).and
      (Reads.see a b)) a).congr fun _ =>
      ⟨fun ⟨x,hx,hf,_,e⟩ => ⟨x,⟨hx,hf⟩,e⟩,
       fun ⟨x,⟨hx,hf⟩,e⟩ => ⟨x,hx,hf,x.property,e⟩⟩
  lower := by
    obtain ⟨a,ha⟩ := L.lower
    obtain ⟨c,hc⟩ := (f.safe a).exists
    obtain ⟨d,hd⟩ := K.lower
    obtain ⟨b,⟨g,hg⟩,hb⟩ := ((hc d).and (eventually_ge_atTop a)).exists
    refine ⟨b, fun x hx => ⟨ha (T.anti hb hx), hd ?_⟩⟩
    obtain ⟨k,h⟩ := hg ⟨x,T.anti hb hx⟩
    rw [(T.see_eq_zero ..).mpr hx, map_zero] at h
    exact (S.see_eq_zero ..).mp h.symm

  upper :=
    let ⟨a,ha⟩ := L.upper
    ⟨a, inf_le_left.trans ha⟩
  rolls {_} h x hx := by
    refine ⟨L.rolls h hx.1, ?_⟩
    change f (T.roll _ x) ∈ K
    rw [Tower.Hom.map_roll]
    exact K.rolls h hx.2

@[simp]
theorem mem_impose {L : T.Lat} {f : T ⟶ₜ S} {K : S.Lat} {x : T} :
    x ∈ L.impose f K ↔ x ∈ L ∧ f x ∈ K := Iff.rfl

variable {ι : Type*}

theorem exists_imposeSet (L : T.Lat) (s : Finset ι) (f : ι → T ⟶ₜ S) (K : S.Lat) :
    ∃ N : T.Lat, ∀ x, x ∈ N ↔ x ∈ L ∧ ∀ i ∈ s, f i x ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨N,hN⟩ := ih
    exact ⟨N.impose (f i) K, fun _ => by
      rw [mem_impose,hN,Finset.forall_mem_insert]
      tauto⟩

def imposeSet (L : T.Lat) (s : Finset ι) (f : ι → T ⟶ₜ S) (K : S.Lat) : T.Lat :=
  (L.exists_imposeSet s f K).choose

@[simp]
theorem mem_imposeSet {L : T.Lat} {s : Finset ι} {f : ι → T ⟶ₜ S} {K : S.Lat} {x : T} :
    x ∈ L.imposeSet s f K ↔ x ∈ L ∧ ∀ i ∈ s, f i x ∈ K :=
  (L.exists_imposeSet s f K).choose_spec _

end OAI.NumberTheory.ShaFiniteness.Tower.Lat
