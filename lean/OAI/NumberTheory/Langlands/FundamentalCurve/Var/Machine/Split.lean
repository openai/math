module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rule
import OAI.NumberTheory.Langlands.Ctx.SplitMore
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Splitting a machine embedding at added pins

We need to use an (essentially unique) deletion of named pins. Given
an embedding m+c→n there is, up to isomorphism, an embedding m→d with
d+c' ≃ n exhibiting this map. Here c' denotes c shifted along the
anchor embedding. We prove existence (`split`) and the corresponding
fullness (`lift`) on isomorphisms.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} {P : Palette N}
variable {m n d : Machine P} {A : Shape}

namespace Machine

abbrev Iso.pins {b c : Loom P A} (s : b.Iso c) :
    Iso (P := P) ⟨A, b⟩ ⟨A, c⟩ := ⟨.refl _, s⟩

/-- Braid the last two. -/
def pinSwap {α : Type} (x y z : Ctx α) : ((x.pair y).pair z).Iso ((x.pair z).pair y) :=
  (Ctx.Iso.assoc ..).trans <| ((Ctx.Iso.refl _).pair (Ctx.Iso.braid ..)).trans <|
    (Ctx.Iso.assoc ..).symm

/-- Existence, with the isomorphism only changing pins. -/
theorem Emb.split (c : Loom P m.A) (i : (m.take c).Emb n) :
    ∃ (b : Loom P n.A) (j : m.Emb ⟨n.A, b⟩)
      (s : (b.pair (shiftL j.a c)).Iso n.pins),
      (j.add c).trans (Iso.pins s).emb = i := by
  let x := shiftL i.a m.pins
  let y := shiftL i.a c
  obtain ⟨z, s, hs⟩ := (((Ctx.Iso.relabelPair ..).emb.trans i.p : (x.pair y).Emb _)).split
  refine ⟨x.pair z, ⟨i.a, .inl ..⟩, (pinSwap x z y).trans s, Emb.ext (fun _ => rfl) ?_⟩
  rintro (k|k)
  · exact hs (.inl k)
  · exact hs (.inr k)

private theorem half {α : Type} {x y z : Ctx α}
    (s : (x.pair z).Iso (y.pair z)) (h : ∀ k, s (.inr k) = .inr k) :
    ∃ t : x.Iso y, ∀ k, s (.inl k) = .inl (t k) := by
  obtain ⟨t, ht⟩ := ((Ctx.Iso.braid ..).trans (s.trans (Ctx.Iso.braid ..))).pair_of_inl
    (fun k => congrArg Sum.swap (h k))
  refine ⟨t, fun k => (Ctx.Iso.braid y z).equiv.injective ?_⟩
  exact congrArg (fun u => u.equiv (.inr k)) ht

namespace Iso

def add (u : n.Iso d) (c : Loom P n.A) :
    (n.take c).Iso (d.take (shiftL u.emb.a c)) :=
  ⟨u.a, (Ctx.Iso.relabelPair ..).symm.trans (u.p.pair (.refl _))⟩

variable [Tensor N]

theorem pins_coh {b c : Loom P A} (s : b.Iso c) :
    (pins s).coh = (IsoA.refl _).tensor (s.coh Plug.cash) := by
  have h : P.trayIso (Equiv.refl A.pos) = IsoA.refl _ :=
    Ctx.Iso.coh_refl _ _
  exact congrArg (·.tensor (s.coh Plug.cash)) h

theorem trans_coh (u : m.Iso n) (v : n.Iso d) :
    (u.trans v).coh = u.coh.trans v.coh := by
  have ht : P.trayIso (u.a.trans v.a) = (P.trayIso u.a).trans (P.trayIso v.a) := by
    symm
    exact (Ctx.Iso.coh_trans ..).symm
  simp only [coh, trans, ht]
  erw [Ctx.Iso.coh_trans, Ctx.Iso.coh_relabel]
  strings!

set_option backward.isDefEq.respectTransparency.types false in
theorem add_coh (u : n.Iso d) (c : Loom P n.A) :
    (u.add c).coh = (n.onTake c).symm.trans
      ((u.coh.tensor (.refl _)).trans (d.onTake (shiftL u.emb.a c))) := by
  simp only [coh, add, Ctx.Iso.coh_trans, Ctx.Iso.coh_pair, Ctx.Iso.coh_symm,
    Ctx.Iso.coh_relabelPair, onTake]
  erw [Ctx.Iso.coh_refl]
  strings!

omit [Tensor N] in
theorem add_align (i : m.Emb n) (u : n.Iso d) (c : Loom P m.A) :
    (i.add c).trans (u.add (shiftL i.a c)).emb = (i.trans u.emb).add c := by
  refine Emb.ext (fun _ => rfl) ?_
  rintro (_|_) <;> rfl

/-- Any isomorphism over the named pins arises from one before
the addition; we give the coherence in a cast-free form. -/
theorem lift (c : Loom P m.A) (i : m.Emb n) (j : m.Emb d)
    (u : (n.take (shiftL i.a c)).Iso (d.take (shiftL j.a c)))
    (hu : (i.add c).trans u.emb = j.add c) :
    ∃ v : n.Iso d, i.trans v.emb = j ∧
      u.coh = (n.onTake (shiftL i.a c)).symm.trans
        ((v.coh.tensor (.refl _)).trans (d.onTake (shiftL j.a c))) := by
  obtain ⟨a, p⟩ := j
  obtain ⟨b, s⟩ := u
  change n.A.pos ≃ d.A.pos at b
  have h : i.a.trans b.toEmbedding = a := congrArg Emb.a hu
  subst a
  let hu' (k : (m.take c).pins.pos) := congrArg (fun e => e.p k) hu
  have hr (k) : s (.inr k) = .inr k := hu' (.inr k)
  obtain ⟨t, ht⟩ := half ((Ctx.Iso.relabelPair ..).trans s) hr
  let v : n.Iso d := ⟨b, t⟩
  have eq : v.add (shiftL i.a c) = ⟨b, s⟩ := by
    refine Iso.ext (fun _ => rfl) ?_
    rintro (k|k)
    · exact (ht k).symm
    · exact (hr k).symm
  refine ⟨v, Emb.ext (fun _ => rfl) (fun k => ?_), ?_⟩
  · exact Sum.inl.inj ((ht (i.p k)).symm.trans (hu' (.inl k)))
  · exact (congrArg coh eq.symm).trans (add_coh ..)

omit [Tensor N] in
theorem symm_trans (u : m.Iso n) : u.symm.trans u = .refl _ :=
  Iso.ext u.a.apply_symm_apply u.p.equiv.apply_symm_apply

omit [Tensor N] in
theorem trans_symm (u : m.Iso n) : u.trans u.symm = .refl _ :=
  Iso.ext u.a.symm_apply_apply u.p.equiv.symm_apply_apply

theorem refl_coh (m : Machine P) : (Iso.refl m).coh = .refl _ := by
  change (Iso.pins (.refl m.pins)).coh = _
  rw [pins_coh, Ctx.Iso.coh_refl]
  strings

end Iso
end Machine
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

