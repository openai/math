module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Toolbelt
import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorFloats

/-!
# A socket armor gives a ready maximal depot
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander

open CategoryTheory.Langlands

open scoped Ac

variable {B : Bench}

/-- Same argument as `../../Low/Link/Release`, not requiring a link. -/
lemma addIso_push (s : Socket B)
    {X E} (p : Sb (s.eye.eval X)) (hp : s.ctrl.Supports ⊥ p)
    (e : IsoA (s.eye.eval (tUnit B.N)) (s.eye.eval E)) :
    (s.eye.active.addIso e X).hom.push p = s.port.cyl E p := by
  rw [← show s.port.active = _ from Active.ext s.fit.wr]
  change (s.eye.eval.map (tRUnit X).inv ≫ₐ s.port.active.wl X e.hom).push _ = _
  have eq : (s.eye.eval.map (tRUnit X).inv).push p = s.port.cyl (tUnit B.N) p := by
    have a : (s.eye.eval.map (tRUnit X).hom).push (s.port.cyl (tUnit B.N) p) = p :=
      s.port.ten.cyl_unit _
    exact (congrArg (s.eye.eval.map (tRUnit X).inv).push a.symm).trans (by
      rw [← Mor.seq_push, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_push])
  rw [Mor.seq_push, eq]
  apply le_antisymm
  · exact s.ctrl.apart hp (s.ctrl.stored.supports_top e.hom) disjoint_bot_left
  · have g := Mor.push_mono (s.port.active.wl X e.hom)
      (s.ctrl.apart hp (s.ctrl.stored.supports_top e.inv) disjoint_bot_left)
    rw [← Mor.seq_push, ← Active.wl_seq, e.inv_hom, Active.wl_aid, Mor.aid_push] at g
    exact g

lemma socket_covers (s : Socket B) (h : s.eye.Rich) (w : B.HasSpread)
    {X} (p : s.palet.Cut X) (hp : s.ctrl.Supports ⊥ p) :
    ∃ E, B.rank E = 1 ∧ ∃ g : Mor (X ⊗ₒ E) (X ⊗ₒ E),
      s.palet.map g ⊤ = s.palet.wr p E := by
  obtain ⟨i, hi⟩ := h.columns p p.incl
  obtain ⟨f,hf⟩ := h.onto (i ≫ₐ p.incl)
  have q : (s.eye.map f).push ⊤ = p := by rw [hf, Mor.push_top, hi, Sb.range_incl]
  obtain ⟨E, u, rank, -, g, hg⟩ := w.one B.S.bank_top (B.s.supports_top f)
  refine ⟨E,rank,g,?_⟩
  change (s.eye.map (B.F.map g)).push ⊤ = _
  rw [hg, Bench.Eye.map_openR, Active.openR, Mor.seq_push, Mor.seq_push]
  rw [Mor.push_top, (IsoA.inv_epic _).range, q]
  exact addIso_push s p hp _

def broadST (K : Ac.{0}) [Tensor K] : STFun K (broad K).cat where
  obj := (broad K).of
  map f := (broad K).arrow (f := f) trivial
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := .refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl

lemma bazaar_ready (a : Armor) (v : a.View) (h : Spigot.Supply a.B.rank) :
    (bazaar (a.socket v)).Ready := by
  let F := broadST a.B.N
  let forget := (broad a.B.N).incl
  constructor
  · intro X
    obtain ⟨r,hr⟩ := h (forget X)
    exact ⟨_,hr.map F fun _ => rfl⟩
  · intro X hX
    obtain ⟨D,one,⟨i⟩⟩ := (a.floats (a.socket v).palet (fun _ => rfl)
      (F := forget X) hX).absorb
    exact ⟨hX,F D,one,⟨F.iso i⟩⟩
  · intro X p hp
    obtain ⟨E,r,g,e⟩ := socket_covers _ (a.rich v) a.spread (X := forget X) p hp.2
    exact ⟨F E,_,r,F.map g,trivial,e⟩

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
