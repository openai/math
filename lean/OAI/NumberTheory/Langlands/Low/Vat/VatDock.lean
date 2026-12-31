module

public import OAI.NumberTheory.Langlands.Low.Vat.VatRebuild
public import OAI.NumberTheory.Langlands.Low.Dock
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.Low.Link.Release
import OAI.NumberTheory.Langlands.WireSys.Amplifier.ReplicaAmp
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.Length.WinLength

/-! The Dock of a full vat. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Low.Vat

open CategoryTheory.Langlands

open scoped Ac
noncomputable section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : TFun N (FB C)} {S : Store.{0}} {B : ChartBook S}
    {K : PackOn B N} (M : Vat F K) {c d : ℝ} {X Y : N}
variable [DirectedStore S] [Wires.ExtensionKit.{0,0}]
    (att : ∀ d (hd : 0 < d), (port F hd).sys.Attained)


variable (hd : 0 < d)

lemma bridge_push (hc : 0 < c) (le : c ≤ d) (p : Sb (eval F d X)) :
    (M.bridge hc).sb ((down _ le).push p) =
      (M.W.down le X).push ((M.bridge hd).sb p) := by
  rw [bridge_sb,bridge_sb,← M.close_lcyl hc B.empty,← M.close_lcyl hd B.empty,
    ← M.close_push hc,lcyl_push F hd]

lemma bridge_pull (hc : 0 < c) (le : c ≤ d) (p : Sb (eval F c X)) :
    (M.bridge hd).sb ((down _ le).pull p) =
      (M.W.down le X).pull ((M.bridge hc).sb p) := by
  rw [bridge_sb,bridge_sb,← M.close_lcyl hd B.empty,← M.close_lcyl hc B.empty,
    ← M.close_pull hc,lcyl_pull F hd]


def link (att : ∀ d (hd : 0 < d), (port F hd).sys.Attained) (hd : 0 < d) :
    Link (port F hd) (M.run.port hd) (M.run.controller d) where
  e := M.bridge hd
  free p := by
    rw [bridge_sb]
    intro m n h
    change M.run.moveSb m _ = M.run.moveSb n _
    rw [M.move_eq hd,M.move_eq hd]
    exact M.free hd p h
  replica q _ _ h := by
    have := att d hd
    obtain ⟨p,hp⟩ := (M.reload_dances hd).descend (M.load hd).full h q
    refine ⟨p,(div_le_div_iff_of_pos_right (M.run.port hd).pos).mp ?_⟩
    rw [← Porthole.dist_tag, ← Porthole.dist_tag]
    exact hp

def flame (att : ∀ d (hd : 0 < d), (port F hd).sys.Attained) :
    Flame M.cloud F .standard where
  link hd := M.link att hd
  down_push hc le p := M.bridge_push _ hc le p
  down_pull hc le p := M.bridge_pull _ hc le p
  map_tau hd s X := by
    change (M.bridge hd).map (tau s _) = _
    erw [← M.tau_hub hd s X]
    apply (M.W.eval _).graphSb_inj.mp
    rw [← (M.bridge hd).graph, ← (M.hub hd).graph, bridge_sb]
  product hd _ _ _ := by
    exact Link.product (B := M.cloud) (H := gadget F hd) (hd := hd) (M.link att hd)

include att in
private lemma get {a : M.W.Mat X Y} (ha : M.run.stored.Supports ⊥ a) (d : ℝ) :
    ∃ f : Mor (win d (F X)) (win d (F Y)),
      ∀ hd : 0 < d, (M.bridge hd).map f = M.W.coeff a d := by
  by_cases hd : 0 < d
  · have h : (M.run.controller d).stored.Supports ⊥ (M.W.coeff a d) := by
      intro m n e
      rw [M.run.controller_move,M.run.controller_move,← M.run.coeff_move,← M.run.coeff_move]
      exact congrArg (M.W.coeff · d) (ha e)
    obtain ⟨f,hf⟩ := ((M.link att hd).free_map_iff _).mp h
    exact ⟨f, fun _ => hf⟩
  · exact ⟨0, fun h => (hd h).elim⟩

include att in
theorem maxMap (full : F.Full) (a : M.W.Mat X Y) (ha : M.run.stored.Supports ⊥ a) :
    ∃ f, M.W.wire.map f = a := by
  choose g hg using M.get att ha
  have nat : ∀ {c d} (le : c ≤ d), down _ le ≫ₐ g c = g d ≫ₐ down _ le := by
    intro c d le
    rcases le_or_gt c 0 with hc|hc
    · have z : IsZeroA (eval F c Y) := len_faithful _ _ (by rw [len_eval,max_eq_right hc,zero_mul])
      exact (z.eq_to _).trans (z.eq_to _).symm
    let hd := hc.trans_le le
    let s : AT (eval F d).toAF (eval F c).toAF :=
      ⟨fun _ => down _ le, fun f => (down_nat _ le).symm⟩
    apply (s.graphSb_inc (X := X) (Y := Y) ..).mp
    apply (M.bridge hc).sb_le_sb.mp
    change (M.bridge hc).sb ((down _ le).push _) ≤ _
    rw [M.bridge_push hd,(M.bridge hd).graph,(M.bridge hc).graph,hg _ hc,hg _ hd]
    let t : AT (M.W.eval d) (M.W.eval c) := ⟨_, fun f => M.W.down_nat le f⟩
    exact (t.graphSb_inc ..).mpr (M.W.coeff_down a le).symm
  obtain ⟨f,hf⟩ := full (FB.mkMor g nat)
  refine ⟨f,M.ext_coeff fun d hd => ?_⟩
  rw [M.W.coeff_wire, ← (M.bridge hd).map_map, ← hg d hd]
  congr 1
  change (win d).map (F.map f) = _
  rw [hf]; rfl

def dock (att : ∀ d (hd : 0 < d), (port F hd).sys.Attained)
    (full : F.Full) (faith : F.Faithful) : Dock M.cloud F where
  toFlame := M.flame att
  full := full
  faithful := faith
  maximal := M.maxMap att full

end
end OAI.NumberTheory.Langlands.Low.Vat
