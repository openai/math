module
public import OAI.NumberTheory.RankCircuits.Crystal.Swap
public import OAI.NumberTheory.RankCircuits.Leaf.RV

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)


open Leaf (Factors Indep Uniform)

def jacket (x : r.Packet u) : r.Packet u := kit (lid x) (lines x) 0

lemma jacket_eq {x y : r.Packet u} :
    jacket x = jacket y ↔ lid x = lid y ∧ lines x = lines y :=
  ⟨fun e => by
    have l := congrArg lid e
    have a := congrArg lines e
    exact ⟨l,a⟩,
    fun ⟨g,h⟩ => by rw [jacket,jacket,g,h]⟩

lemma jacket_complete : Function.Injective (fun x : r.Packet u => (drum x, jacket x)) := by
  intro x y e
  obtain ⟨d,j⟩ := Prod.mk.inj e
  exact packet_ext (jacket_eq.mp j).1 (jacket_eq.mp j).2 d

lemma lines_jacket : Factors (lines (r:=r) (u:=u)) jacket :=
  fun _ _ e => (jacket_eq.mp e).2

lemma drum_quality :
    Uniform (drum (r:=r) (u:=u)) ∧ Indep (drum (r:=r) (u:=u)) jacket := by
  let e : r.Packet u ≃ r.Dummy u × (Lid r u × r.Letters u) :=
    ⟨fun x => (drum x,lid x,lines x),fun (d,l,a) => kit l a d,fun _ => rfl,fun _ => rfl⟩
  have eq : Uniform (fun x : r.Packet u => (drum x,lid x,lines x)) := .equiv e
  exact ⟨eq.comp .fst,(Indep.of_uniform eq).of (.refl _) (fun _ _ h => jacket_eq.mpr (Prod.mk.inj h))⟩

variable {a b : StdDuet r} (h : a.Next b)

def reed (x : r.Packet u) : r.Dummy u := remnant h (note a x)

def core (x : r.Packet u) : r.Letters u :=
  write a ((slicer h u).symm (0, port h (note a x))) (lines x)

lemma core_eq (x y : r.Packet u) :
    core h x = core h y ↔
      port h (note a x) = port h (note a y) ∧
      note b x = note b y ∧
      ∀ k, Outside a k → Outside b k → lines x k = lines y k := by
  unfold core
  constructor
  · intro e
    have ea := congrArg (listen a) e
    have eb := congrArg (listen b) e
    rw [listen_write,listen_write,Equiv.apply_eq_iff_eq] at ea
    rw [write_ne (b_out h),write_ne (b_out h)] at eb
    refine ⟨(Prod.mk.inj ea).2,eb,fun k ha _ => ?_⟩
    simpa only [write_out _ _ _ ha] using congrFun e k
  · rintro ⟨ea,eb,f⟩
    refine notes_ext a (by rw [listen_write, listen_write, ea]) ?_
    intro k ha
    rw [write_out _ _ _ ha,write_out _ _ _ ha]
    rcases in_or_out b k with ⟨i,rfl⟩|hb
    · exact congrFun eb i
    · exact f k ha hb

lemma reed_lines : Factors (reed (u:=u) h) lines := by
  intro _ _ e
  rw [reed,reed,note,note,e]

lemma core_lines : Factors (core (u:=u) h) lines := by
  intro _ _ e
  rw [core,core,note,note,e]

lemma lines_core : Factors lines (fun x : r.Packet u => (core h x, reed h x)) := by
  intro x y e
  obtain ⟨g,er⟩ := Prod.mk.inj e
  obtain ⟨ea,eb,eo⟩ := (core_eq h x y).mp g
  exact both_lines ((slicer h u).injective (Prod.ext er ea)) eb eo

lemma core_sw_factors :
    Factors (fun x : r.Packet u => core h (sw h x)) (core h) := by
  intro x y e
  obtain ⟨ea,eb,eo⟩ := (core_eq h x y).mp e
  refine (core_eq h ..).mpr ?_
  rw [port_sw,port_sw,note_b_sw,note_b_sw]
  exact ⟨eb,ea,fun k ha hb =>
    by rw [sw_out _ _ _ ha hb,sw_out _ _ _ ha hb, eo k ha hb]⟩

lemma core_sw_same :
    Leaf.Same (fun x : r.Packet u => core h (sw h x)) (core h) :=
  ⟨core_sw_factors h,fun _ _ e => by simpa only [sw_twice] using core_sw_factors h e⟩

lemma core_reed : Indep (core (u:=u) h) (reed h) :=
  ((drum_quality.2.of (.refl _) ((core_lines h).trans lines_jacket)).pull
    (.equiv (swingPacket h u))).symm.of (core_sw_same h).2 (.refl _)

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
