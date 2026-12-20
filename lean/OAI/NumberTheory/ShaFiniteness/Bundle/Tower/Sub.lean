module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Lat

/-! Tower of a full subobject. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

namespace Sub
variable (U : T.Sub) {a b c d : ℝ}

/-- Piece on a bar. -/
def piece (a b : ℝ) : (T.bar a b).Cut := U.adm.trace a b

theorem mem_piece {U : T.Sub} {z : T.bar a b} :
    z ∈ U.piece a b ↔ ∃ x : T.suf a, x.val ∈ U ∧ T.see a b x = z := .rfl

theorem trim_map_piece (ha : c ≤ a) (hb : d ≤ b) :
    (T.trim ha hb).map (U.piece a b) ≤ U.piece c d := by
  rw [Obj.Hom.map_le]
  rintro _ ⟨x,hx,rfl⟩
  rw [trim_see]
  exact ⟨_,hx,rfl⟩

theorem slide_mem_piece (s) {z} (hz : z ∈ U.piece a b) :
    T.slide s a b z ∈ U.piece (a+s) (b+s) := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [slide_see]
  exact ⟨_,U.rolls s hx,rfl⟩

def narrow (a : ℝ) := (T.suf a).comap U.sg.subtype

def brief (a : ℝ) : U.narrow a →+ T.suf a :=
  ⟨⟨fun x => ⟨x.val.val,x.property⟩,rfl⟩, fun _ _ => rfl⟩

def briefSee (a b) : U.narrow a →+ (U.piece a b).sub :=
  ((T.see a b).comp (U.brief a)).codRestrict (U.piece a b).sg
    (fun x => ⟨_,x.val.property,rfl⟩)


@[implicit_reducible]
def sub : Tower M where
  α := U.sg
  suf := U.narrow
  run s := ((T.run s).comp U.sg.subtype).codRestrict U.sg
    (fun x => U.rolls s x.property)
  anti _ _ h _ hx := T.anti h hx
  cover x := T.cover x.val
  sep x h := Subtype.ext (T.sep x.val h)
  complete x h := by
    obtain ⟨y,hy⟩ := T.complete (fun n => (x n).val) h
    refine ⟨⟨y,U.closed y ?_⟩,hy⟩
    intro a
    obtain ⟨n,hn⟩ := exists_nat_gt a
    exact ⟨_,(x n).property,T.anti hn.le (hy n)⟩
  run_zero x := Subtype.ext (T.run_zero x.val)
  run_add s t x := Subtype.ext (T.run_add s t x.val)
  run_mem s := fun h => T.run_mem s h
  bar a b := (U.piece a b).sub
  see := U.briefSee
  surj a b := by
    intro z
    obtain ⟨x,hx,e⟩ := mem_piece.mp z.property
    exact ⟨⟨⟨x,hx⟩,x.property⟩,Subtype.ext e⟩
  see_eq_zero x := by
    rw [Subtype.ext_iff]
    exact T.see_eq_zero (U.brief _ x)
  trim_ex ha hb :=
    ⟨(T.trim ha hb).subMap _ _ (U.trim_map_piece ha hb),
      fun x => Subtype.ext (T.trim_see ha hb (U.brief _ x))⟩
  slide_ex s a b :=
    ⟨fun z => ⟨_,U.slide_mem_piece s z.property⟩,
      Motion.of_inj (U.piece _ _).incl (U.piece _ _).incl_injective
        ((T.semi_slide s a b).pre (U.piece _ _).incl.isHom),
      fun x => Subtype.ext (T.slide_see s (U.brief a x))⟩

def incl : U.sub ⟶ₜ T :=
  ⟨U.sg.subtype, fun _ _ => rfl,
   Safe.aligned fun _ _ => ⟨(U.piece _ _).incl, fun x => ⟨x.property,rfl⟩⟩⟩

theorem incl_apply (x : U.sub) : U.incl x = x.val := rfl

def rank : ℝ := U.sub.rank


theorem adm_sub {P : T → Prop} (h : T.Adm (fun x => x ∈ U ∧ P x)) :
    U.sub.Adm (fun x => P (U.incl x)) := by
  intro a b
  refine ⟨(U.piece a b).incl.comap (h.trace a b), fun z => ?_⟩
  rw [Obj.Hom.mem_comap, Adm.mem_trace]
  exact ⟨fun ⟨x,⟨hx,k⟩,e⟩ => ⟨⟨⟨x,hx⟩,x.property⟩,k,Subtype.ext e⟩,
    fun ⟨x,hx,e⟩ => ⟨U.brief a x, ⟨x.val.property,hx⟩,
      congrArg (U.piece a b).incl e⟩⟩

def subLat (L : T.Lat) : U.sub.Lat where
  sg := L.sg.comap U.incl.toAdd
  adm := U.adm_sub (P := (· ∈ L)) (U.adm.inter L.adm L.lower.choose_spec)
  lower := let ⟨a,h⟩ := L.lower; ⟨a,fun _ hx => h hx⟩
  upper := let ⟨a,h⟩ := L.upper; ⟨a,fun _ hx => h hx⟩
  rolls h _ k := L.rolls h k

@[simp] theorem mem_subLat {L} {x} : x ∈ U.subLat L ↔ U.incl x ∈ L := .rfl


def subSub (V : T.Sub) (h : V ≤ U) : U.sub.Sub where
  sg := V.sg.comap U.incl.toAdd
  adm := U.adm_sub (P := (· ∈ V)) (V.adm.congr fun _ => ⟨fun k => ⟨h k,k⟩, And.right⟩)
  rolls s := fun _ hx => V.rolls s hx
  closed x k := V.closed (U.incl x) fun a =>
    let ⟨y,hy,e⟩ := k a; ⟨U.incl y,hy,e⟩

@[simp] theorem mem_subSub {V h} {x} :
    x ∈ U.subSub V h ↔ U.incl x ∈ V := .rfl

end OAI.NumberTheory.ShaFiniteness.Tower.Sub
