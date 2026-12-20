module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Lat

/-! Quotient windows. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

namespace Lat

structure Pane (L K : T.Lat) where
  obj : H.Obj
  q : L.sg →+ obj
  surj : Function.Surjective q
  ker (x) : q x = 0 ↔ x.val ∈ K
  reads : T.Reads obj (fun x z => ∃ h, q ⟨x,h⟩ = z)

theorem pane_exists (L K : T.Lat) : Nonempty (L.Pane K) := by
  obtain ⟨a,ha⟩ := L.upper
  obtain ⟨b,hb⟩ := K.lower
  let D := K.adm.trace a b
  let g := D.proj
  let r : L.sg →+ D.quot :=
    g.toAdd.comp ((T.see a b).comp (AddSubgroup.inclusion ha))
  have hr : T.Reads D.quot (fun x z => ∃ h, r ⟨x,h⟩ = z) :=
    ((L.adm.reads L.lower.choose_spec).and ((Reads.see a b).post g)).congr fun x z =>
      ⟨by rintro ⟨h,_,⟨_,rfl⟩,e⟩; exact ⟨h,e⟩,
       fun ⟨h,e⟩ => ⟨h,_,⟨ha h,rfl⟩,e⟩⟩
  have k : D.quot.IsCut (fun z => ∃ x, r x = z) :=
    (Adm.top.project hr a).congr fun _ =>
      ⟨fun ⟨_,_,_,e⟩ => ⟨_,e⟩,
       fun ⟨x,e⟩ => ⟨⟨_,ha x.property⟩,trivial,x.property,e⟩⟩

  let U := k.cut
  let q := r.codRestrict U.sg fun x => ⟨x,rfl⟩
  refine ⟨U.sub, q, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x,e⟩ := z.property
    exact ⟨x,Subtype.ext e⟩
  · intro x
    change (q x : U.sub) = 0 ↔ _
    rw [← U.incl_injective.eq_iff, map_zero]
    change D.proj (T.see a b ⟨_,ha x.property⟩) = 0 ↔ _
    rw [Cut.proj_eq_zero]
    constructor
    · rintro ⟨y,hy,e⟩
      have ht : (x:T) - (y:T) ∈ K := hb ((T.see_eq_see ..).mp e.symm)
      simpa using K.add_mem ht hy
    · exact fun hx => ⟨_,hx,rfl⟩
  · exact (hr.arg U.incl).congr fun x z =>
      exists_congr fun _ => ⟨fun h => U.incl_injective h, fun h => congrArg U.incl h⟩

def pane (L K : T.Lat) : L.Pane K := Classical.choice (pane_exists L K)

def window (L K : T.Lat) : H.Obj := (L.pane K).obj
def cls (L K : T.Lat) : L.sg →+ L.window K := (L.pane K).q

theorem cls_surj (L K : T.Lat) : Function.Surjective (L.cls K) := (L.pane K).surj
@[simp] theorem cls_eq_zero (L K : T.Lat) (x) : L.cls K x = 0 ↔ x.val ∈ K :=
  (L.pane K).ker x

theorem cls_eq_cls (L K : T.Lat) (x y) :
    L.cls K x = L.cls K y ↔ x.val - y.val ∈ K := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]; rfl


theorem reads_cls (L K : T.Lat) :
    T.Reads (L.window K) (fun x y => ∃ h, L.cls K ⟨x,h⟩ = y) :=
  (L.pane K).reads

end Lat

theorem Adm.isCut {P} (h : T.Adm P) (L K : T.Lat) :
    (L.window K).IsCut (fun z => ∃ x : L.sg, P x ∧ L.cls K x = z) := by
  obtain ⟨a,ha⟩ := L.upper
  exact (h.project (L.reads_cls K) a).congr fun _ =>
    ⟨fun ⟨_,hx,_,e⟩ => ⟨_,hx,e⟩,
     fun ⟨x,hx,e⟩ => ⟨⟨_,ha x.property⟩,hx,x.property,e⟩⟩

def Sub.cut (U : T.Sub) (L K : T.Lat) : (L.window K).Cut :=
  (U.adm.isCut L K).cut

theorem Sub.mem_cut {U : T.Sub} {L K : T.Lat} {z} :
    z ∈ U.cut L K ↔ ∃ x : L.sg, x.val ∈ U ∧ L.cls K x = z := .rfl

def Lat.cut (U L K : T.Lat) : (L.window K).Cut :=
  (U.adm.isCut L K).cut

theorem Lat.mem_cut {U L K : T.Lat} {z} :
    z ∈ U.cut L K ↔ ∃ x : L.sg, x.val ∈ U ∧ L.cls K x = z := .rfl

theorem Lat.Pane.map_ex {L K : T.Lat} {N D : S.Lat}
    (P : L.Pane K) (Q : N.Pane D)
    (f : T ⟶ₜ S) (h : f.Sends L N) (k : f.Sends K D) :
    ∃ g : P.obj ⟶ₒ Q.obj, ∀ x, g (P.q x) = Q.q ⟨_,h x.property⟩ := by
  obtain ⟨a,ha⟩ := L.upper
  choose r hr using P.surj
  let g (z : P.obj) := Q.q ⟨_,h (r z).property⟩
  have e (x : L.sg) : g (P.q x) = Q.q ⟨_,h x.property⟩ := by
    let y := r (P.q x)
    have he : P.q y = P.q x := hr _
    change Q.q ⟨_,h y.property⟩ = _
    rw [← sub_eq_zero, ← map_sub, P.ker] at he
    rw [← sub_eq_zero, ← map_sub, Q.ker]
    change f _ - f _ ∈ D
    rw [← map_sub]
    exact k he
  refine ⟨⟨g,?_⟩,e⟩
  refine (Adm.top.project ((P.reads.arg (Obj.fst P.obj Q.obj)).and
      ((Q.reads.pre f.safe).arg (Obj.snd ..))) a).congr ?_

  rintro ⟨z,w⟩
  constructor
  · rintro ⟨x,_,⟨hx,hx'⟩,_,k'⟩
    exact (congrArg g hx'.symm).trans ((e _).trans k')
  · intro hz
    exact ⟨⟨_, ha (r z).property⟩, trivial, ⟨_,hr z⟩, _, hz⟩

def Hom.win {L K : T.Lat} {N D : S.Lat}
    (f : T ⟶ₜ S) (h : f.Sends L N) (k : f.Sends K D) : L.window K ⟶ₒ N.window D :=
  ((L.pane K).map_ex (N.pane D) f h k).choose

@[simp] theorem Hom.win_cls {L K : T.Lat} {N D : S.Lat}
    (f : T ⟶ₜ S) (h : f.Sends L N) (k : f.Sends K D) (x) :
    f.win h k (L.cls K x) = N.cls D ⟨_,h x.property⟩ :=
  ((L.pane K).map_ex (N.pane D) f h k).choose_spec x

/-- Signed index, in length units. -/
def Lat.idx (L K : T.Lat) : ℝ := ((L.window K).vol - (K.window L).vol) / M.unit

instance : Len T.Lat := ⟨fun L => L.idx 0⟩

/-- Signed index on a full subobject. -/
def Sub.idx (U : T.Sub) (L K : T.Lat) : ℝ :=
  (len (U.cut L K) - len (U.cut K L)) / M.unit

end OAI.NumberTheory.ShaFiniteness.Tower
