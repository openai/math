module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cue

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Trials with displacement, eventually fitting every inventory.
-/

namespace Trials

open Filter cpx
open scoped Topology

variable {flat : Prop} {a : Crew M D}
  (w : a.Sound e flat) (s : Word e)

structure Trial (e : Edict M D ι) (a : Crew M D) where
  stamp : Stamp M
  x : Moor e stamp
  r : Reader M D
  valid : a r

include w in
lemma audit (b : Trial e a) : Audit (Course.full e) e.head b.stamp b.r :=
  audited_full w.basic w.rise (w.verified _ b.valid) (by rw [← b.x.at_stamp]; exact b.x.ok.stamp)

@[instance_reducible]
def page (b : Trial e a) : e.program.test.Reading b.r.heart.C :=
  (audit w b).page b.x

def shifts : Shifts I D := w.controls.choose

lemma near : NearZero e (shifts w) := w.controls.choose_spec.1
lemma controls : a.Controls e (shifts w) flat := w.controls.choose_spec.2

def tests : Filter (Trial e a) where
  sets := {P | ∃ A, Own e A ∧
    ∀ᶠ n in atTop, ∀ b : Trial e a, b.x.pre.tag = shifts w s.tag n → b.x.fits A → b ∈ P}
  univ_sets := ⟨_,.empty,.of_forall fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := fun ⟨_,o,h⟩ g => ⟨_,o,h.mono fun _ f _ k z => g (f _ k z)⟩
  inter_sets := fun ⟨_,o,h⟩ ⟨_,p,j⟩ => ⟨_,o.join p,(h.and j).mono
    fun _ f _ k z => ⟨f.1 _ k (z.mono (In.left ..)),f.2 _ k (z.mono (In.right ..))⟩⟩


lemma fits {A} (o : Own e A) : ∀ᶠ b in tests w s, b.x.fits A :=
  ⟨_,o,.of_forall fun _ _ _ => id⟩

lemma has (p : e.Packet) : ∀ᶠ b in tests w s, b.x.has p :=
  fits w s (own p)

lemma displaced {P : Entry I D → Prop} (h : ∀ᶠ n in atTop, P (shifts w s.tag n)) :
    ∀ᶠ b in tests w s, P b.x.sheet.tag :=
  ⟨_,.empty,h.mono fun _ g b k _ => by change P _; rw [Context.tag,k]; exact g⟩

lemma dom_self : ∀ᶠ b in tests w s, b.x.dom e.head s.pkt :=
  (has w s s.pkt).and (displaced w s (P := fun z => e.head.Live (z+s.tag))
    ((near w).live _ s.ok.approaches.supports))

lemma location (p : e.Packet) :
    Tendsto (fun b => Lab.qr (e.head.lab (b.x.tag p))) (tests w s)
      (𝓝 (Lab.qr (e.head.lab p.val.tag - e.head.lab s.tag))) := by
  have h : Tendsto (fun b => Lab.qr (e.head.lab (b.x.sheet.tag + s.tag))) (tests w s) (𝓝 0) :=
    fun U g => displaced w s (P := fun z => Lab.qr (e.head.lab (z+s.tag)) ∈ U)
       (((near w).displace _ s.ok.approaches.supports) g)
  rw [← zero_add (Lab.qr (_ - _))]
  refine (h.add_const _).congr' (.of_forall fun b => ?_)
  dsimp only
  rw [← map_add, lab_add w.basic, add_assoc, add_sub_cancel, ← lab_add w.basic]
  rfl


lemma domain {p} (d : Beyond s p) : ∀ᶠ b in tests w s, (page w b).dom p :=
  (has w s p).and (((location w s p).eventually (e.head.cone.isOpen.mem_nhds d)).mono
    fun b => live w.basic (b.x.supports p))

lemma covered {X} (d : Cover X (Beyond s)) :
    ∀ᶠ b in tests w s, Cover X (page w b).dom :=
  eventually_all.mpr fun i => domain w s (d i)

def Cert (X) (k) := ∀ᶠ b in tests w s, (page w b).reads X k

end Trials

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
