module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Probe

/-!
# Comparing stages: removing extra catalyst letters

The minimal stage uses precisely the quotient by periods. Other catalysts
over the same box are just cold enlargements. Also records probe comparison
rules for stages.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Canvas Lab

variable {H : Geo finiteKit} {T r : ℝ} {M : Lab finiteKit} {Z : Type} [MetricSpace Z]

lemma Probe.compare (p : Probe H T M Z)
    {A N A' N' P Q : Lab finiteKit} (ea : Gate A' (A.prod P)) (en : Gate N' (N.prod Q))
    {x : State H (Scene A N M)} {y : State H (Scene A' N' M)}
    (hc : Close r (tile id y) (
      tile (fun i => (((ea i.1.1).1, (en i.1.2).1), i.2)) x *
      tile (fun i => (ea i.1.1).2) (0 : State H P) *
      tile (fun i => (en i.1.2).2) (anchor H Q T))) :
    dist (p.read y) (p.read x) ≤ r := by
  obtain ⟨z, hz, h⟩ := hc.at_tile
  rw [←p.grow ea en _ _ hz.symm]
  exact (p.lip ..).trans h

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {D : ALab finiteKit}
  {m : Msg ι B M} {J : Mark ι B D} {x : State H D.lab}

namespace Stage
structure Base (s : Stage ι B) (m : Msg ι B M) (J : Mark ι B D) : Prop extends s.Valid m J where
  model : s.a.Models J.J0 (s.ground m)

variable {s : Stage ι B}
omit [Fintype ι] in
lemma Valid.exists_base (hs : s.Valid m J) :
    ∃ b : Catalyst ι B, Base ⟨b, s.b⟩ m J :=
  let ⟨b, h⟩ := hs.covers.minimal
  ⟨b, ⟨h.covers le_rfl hs.covers.le, hs.supports, hs.mem⟩, h⟩

variable [Control H]
lemma Base.tile_glow (hs : s.Base m J) (hv : J.Valid) (cap : Caps D x 0 T)
    {I : Type*} (p : I → G ι B) (hp : ∀ i, p i ∈ s.ground m)
    (n : I → s.b.Noise) (v : I → M) :
    tile (fun i => ((s.a.q (p i), n i), v i)) (s.input m J T x) =
      glow (s.ground m) J T x (fun i => p i + m.m (v i) + s.b.node m.σ (n i)) *
        tile (fun i => (n i, v i)) (s.b.state H m.smooth T) := by
  have hm i := (s.ground m).add_mem (hp i) (hs.mem (v i))
  rw [hs.tile_input, hs.model.glow hs.covers.le hv cap (fun i =>
    (s.ground m).add_mem (hm i) (s.b.node_mem _ (n i)))]
  congr 2
  funext i
  rw [Function.comp_apply, hs.model.add _ (hm i) _ (s.b.node_mem _ _),
    hs.model.add _ (hp _) _ (hs.mem _)]
  rfl

variable [Split H]

lemma Valid.remove (hs : s.Valid m J) {b : Catalyst ι B} (hb : (Stage.mk b s.b).Base m J)
    (hv : J.Valid) (cap : Caps D x 0 T) :
    ∃ (P : Lab finiteKit) (e : Gate s.a.C.lab (b.C.lab.prod P)),
      tile id (s.input m J T x) =
        tile (fun i => (((e i.1.1).1, i.1.2), i.2)) ((Stage.mk b s.b).input m J T x) *
          tile (fun i => (e i.1.1).2) (0 : State H P) := by
  obtain ⟨K, h⟩ := hs.covers.exists_models
  obtain ⟨P, p, hp⟩ := h.sub_trans le_rfl (h.le_period hs.covers) hb.model.le
  let d (i : b.C.lab.prod P) := p i.2 + hb.model.rep i.1
  have hd : Transversal K (s.ground m) d := (hp.prod hb.model.transversal).comp (Equiv.prodComm _ _)
  let e := (h.encode hd).symm
  refine ⟨P, e, ?_⟩
  let g (i : s.label M) := d (e i.1.1)
  have ha u : s.a.q (d (e u)) = u := by rw [←h.encode_apply hd]; exact Gate.apply_symm_apply .. 
  have hbq u : b.q (d u) = u.1 := by
    unfold d
    rw [hb.model.add _ (hb.model.le (hp.mem _)) _ (hb.model.rep_mem _),
      (hb.model.zero_iff (hb.model.le (hp.mem _))).mpr (hp.mem _), zero_add, hb.model.q_rep]
  have fill := hs.fills hv cap g (fun _ => hd.mem _) (fun i => i.1.2) Prod.snd
  have fill' := hb.fills hv cap g (fun _ => hd.mem _) (fun i => i.1.2) Prod.snd
  simp only [g, ha] at fill
  change Fills (tile (fun i => ((b.q (g i), i.1.2), i.2))
    ((Stage.mk b s.b).input m J T x)) _ at fill'
  simp only [g, hbq] at fill'
  refine fill.eq (fill'.plus_right (fills_zero ..)) rfl ?_ (hs.low hv cap)
  rw [tile_mul, valid_tile_iff]
  refine ⟨⟨⟨_, fun i => ((e.symm (i.1.1.1, i.2), i.1.1.2), i.1.2), ?_, ?_⟩, trivial⟩, fun _ => rfl⟩
  · intro i; simp
  · intro i; simp

lemma Valid.remove_read (p : Probe H T M Z) (hs : s.Valid m J)
    {b : Catalyst ι B} (hb : (Stage.mk b s.b).Base m J)
    (hv : J.Valid) (cap : Caps D x 0 T) :
    p.read (s.input m J T x) = p.read ((Stage.mk b s.b).input m J T x) := by
  obtain ⟨P, e, h⟩ := hs.remove hb hv cap
  refine p.grow e (Q:=finiteKit.unit) ⟨(Equiv.prodPUnit _).symm, trivial⟩ _ _ ?_
  rw [tile_unit, mul_one]
  exact h

def wound (s : Stage ι B) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ)
    (x : State H D.lab) (f : s.a.C → M → s.b.Noise) :=
  push (wind s.a.C.lab s.b.noise M f) (s.input m J T x)

omit [Control H] [Split H] in
lemma tile_wound (s : Stage ι B) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ)
    (x : State H D.lab) (f : s.a.C → M → s.b.Noise) :
    tile id (s.wound m J T x f) =
      tile (fun i => ((i.1.1, i.1.2 - f i.1.1 i.2), i.2)) (s.input m J T x) := by
  rw [wound, tile_push]
  congr 1
  funext i
  rw [sub_eq_add_neg]
  rfl

lemma Valid.wound_read (p : Probe H T M Z) (hs : s.Valid m J)
    (full : s.Full m.σ) (hv : J.Valid) (cap : Caps D x 0 T)
    (f : s.a.C → M → s.b.Noise) :
    p.read (s.wound m J T x f) = p.read (s.input m J T x) :=
  p.steady _ _ _ _ (hs.low hv cap) (hs.noise hv cap full)

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
