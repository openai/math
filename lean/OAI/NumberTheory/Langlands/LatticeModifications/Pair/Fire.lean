module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine.Ignition
public import OAI.NumberTheory.Langlands.Offer
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectSwap
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ActionA.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Making a component coupling

We turn a `Bend` with its internal seed mask into a `Fuse`, using
splicing. This is the return step of P4 `pair:program`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA hiding amp

variable {A : Ac.{0}} [Tensor A]

section

variable {X B v v' : A}

/-- Change from seed order to literal order. -/
private def ferry (X B v : A) :
    IsoA (X ⊗ₒ B ⊗ₒ v) ((B ⊗ₒ X) ⊗ₒ v) :=
  (tAssoc X B v).symm.trans ((tRight v).iso (tBraid X B))

private lemma ferry_hom :
    (ferry X B v).hom = (tAssoc _ _ _).inv ≫ₐ (tBraid X B).hom ▷ₐ v := rfl

private lemma ferry_nat (X B) (g : Mor v v') :
    X ◁ₐ (B ◁ₐ g) ≫ₐ (ferry X B v').hom =
      (ferry X B v).hom ≫ₐ (B ⊗ₒ X) ◁ₐ g := by
  rw [ferry_hom, ← Mor.seq_assoc, tAssoc_inv_nat, tMap_aid, ferry_hom,
    Mor.seq_assoc, Mor.seq_assoc, wl_seq_wr, wr_seq_wl]

private lemma ferry_amp [Abel A] (U : Sb (X ⊗ₒ v)) :
    (ferry X B v).hom.push (amp B U) = padL B U := by
  apply (tAssoc B X v).hom_monic.push_injective
  rw [amp_eq, ← Mor.seq_push, ferry_hom, Mor.seq_assoc, ← cross_hom, padL,
    (tAssoc ..).hom_epic.push_pull, (cross ..).hom_epic.push_pull]

private lemma amp_padR [Abel A] (U : Sb (X ⊗ₒ v)) :
    amp B U = (X ◁ₐ (tBraid v B).hom).push (padR B U) := by
  unfold amp padR
  rw [← braid_left_sub, ← Mor.seq_push (tBraid ..).hom, ← cross_braid, ← Mor.seq_push,
    Mor.seq_assoc, ← wl_seq, tSymmetry, tMap_aid, Mor.seq_aid]


variable {C : Ac.{0}} [Abel C] {T : ActionA C A} {i : ModFun (regular A) T}

private lemma ferry_cyl
    (b : (T.right B).Exact) (h : (T.right v).Exact) (K : Sb (i X)) :
    (i.map (ferry X B v).hom).push (i.cyl (B ⊗ₒ v) K) =
      i.cyl v (i.front B K) := by
  rw [ModFun.front, i.cyl_push h, ← i.cyl_assoc b h, ← Mor.seq_push, ← i.map_seq]
  change (i.map ((tAssoc X B v).hom ≫ₐ (ferry ..).hom)).push _ = _
  rw [ferry_hom, IsoA.hom_inv_seq]
  rfl

variable [Measured C] [Abel A] [Measured A] [TensorMeasured A]

private lemma Dock.score_amp (d : Dock T) (hi : i.toAF.Exact)
    (p : d.Socket i (B ⊗ₒ X)) (L : A) (U : Sb (X ⊗ₒ v)) :
    d.score p (amp L U) = len A L * d.score p U := by
  have iz := hi.seq d.hz.exact
  rw [score, amp_padR, padL_push, tMap_aid, ← pad_comm, score]
  exact (Plug.gap_push_iso _ _ iz d.hr.exact ((tLeft _).iso _) (p.extend_nat _) _).trans
    (p.gap_padR iz d.hr.exact d.m _ _)

end

/-- Change-of-coordinates for a relation image. -/
private lemma rel_square
    {D : Ac.{0}} [Abel D] {U X Y U' X' Y' : D}
    {l : Mor U X} {r : Mor U Y} {l' : Mor U' X'} {r' : Mor U' Y'}
    (u : IsoA U U') (x : IsoA X X') (y : IsoA Y Y')
    (sq : l ≫ₐ x.hom = u.hom ≫ₐ l')
    (sq' : r ≫ₐ y.hom = u.hom ≫ₐ r') :
    x.hom.push (l.push r.ker) = l'.push r'.ker := by
  have k : u.hom.pull r'.ker = r.ker := by
    rw [← Mor.ker_seq, ← sq', Mor.ker_seq, y.hom_monic.ker, Mor.pull_bot]
  rw [← Mor.seq_push, sq, Mor.seq_push, ← k, u.hom_epic.push_pull]

namespace Engine.Bend

open CategoryTheory.Langlands

variable {s : Format} {e : Engine A s} (b : e.Bend)

variable (co : e.coeffAction.Coherent) {X : A} (θ : e.Theta X)

private abbrev inFun : ModFun (regular A) b.action :=
  (e.coeffAction.orbitLeft co e.one).seq b.loc

private def mask : Sb ((b.inFun co) X) :=
  (b.loc.map θ.left).push (b.loc.map θ.right ≫ₐ b.d.app e.seed).ker

private lemma mask_cyl (v : A) (h : (b.action.right v).Exact) :
    (b.inFun co).cyl v (b.mask co θ) =
      (b.loc.map (θ.inWire v)).push (b.loc.map (θ.inBox v) ≫ₐ b.d.app _).ker := by
  erw [ModFun.cyl, mask, h.sub_push, h.sub_ker]
  apply rel_square (b.loc.move θ.src v) _ (b.mu.move e.seed v)

  · change b.action.map _ (aid v) ≫ₐ (b.loc.move (e.real X) v).hom ≫ₐ
      b.loc.map (e.coeffAction.assoc e.one X v).hom = _
    rw [← Mor.seq_assoc, b.loc.natural, Mor.seq_assoc, ← b.loc.map_seq, Theta.inWire]
    rfl
  · erw [AF.map_seq, Mor.seq_assoc, b.d.natural_move e.seed v]
    change b.action.map _ (aid v) ≫ₐ
      ((b.loc.move (e.box e.seed) v).hom ≫ₐ b.loc.map (e.boxData.move e.seed v).hom) ≫ₐ _ = _
    erw [← Mor.seq_assoc, ← Mor.seq_assoc, b.loc.natural, Mor.seq_assoc _ _ (b.loc.map _),
      ← b.loc.map_seq, Mor.seq_assoc]
    rfl

variable [Abel A] [Measured A] (d : Dock b.action)
  (P : Program X) (p : d.Socket (b.inFun co) P.wire)

private abbrev base : AF A d.env :=
  ((b.inFun co).seq d.z).toAF

private def fuse : e.Fuse X where
  p := P
  env := d.env
  loc := b.loc.toAF.seq d.z.toAF
  raw := d.raw.toAF
  mu := b.mu.toAF.seq d.z.toAF
  d := b.d.toAT.post d.z.toAF
  bridge := {
    app v := ((b.base co d).iso (ferry X P.bat v)).trans (p.extend v)
    natural := by
      intro v w g
      change (b.base co d).map (X ◁ₐ (P.bat ◁ₐ g)) ≫ₐ (b.base co d).map (ferry X P.bat w).hom ≫ₐ
        (p.extend w).hom =
        ((b.base co d).map (ferry X P.bat v).hom ≫ₐ (p.extend v).hom) ≫ₐ _
      erw [← Mor.seq_assoc, ← AF.map_seq, ferry_nat, AF.map_seq, Mor.seq_assoc,
        p.extend_nat, ← Mor.seq_assoc]
      rfl
  }

private lemma fuse_score (hi : (b.inFun co).toAF.Exact)
    {v : A} (U : Sb (X ⊗ₒ v)) :
    (b.fuse co d P p).score U = d.score p U := by
  let F := b.base co d
  have ex : F.Exact := hi.seq d.hz.exact
  have eq :
      (F.map (ferry X P.bat v).hom ≫ₐ (p.extend v).hom).push (F.sub (amp P.bat U)) =
      (p.extend v).hom.push (F.sub (padL P.bat U)) := by
    rw [Mor.seq_push, ← ex.sub_push, ferry_amp]
  exact congrArg ((len d.env).sbDist · _) eq

private lemma fuse_prekernel (v : A) (h : (b.action.right v).Exact) :
    (b.fuse co d P p).prekernel θ v = d.z.sub ((b.inFun co).cyl v (b.mask co θ)) := by
  rw [b.mask_cyl co θ v h]
  erw [d.hz.exact.sub_push, d.hz.exact.sub_ker, d.z.map_seq]
  rfl

variable [TensorMeasured A]

private def matched : Prop :=
  p.hom.push (d.z.sub ((b.inFun co).front P.bat (b.mask co θ))) = d.raw.sub P.cut

private lemma kernel (match' : b.matched co θ d P p)
    (m : b.action.IsMeasured) (v : A) :
    ((b.fuse co d P p).bridge.app v).hom.push
        ((b.fuse co d P p).prekernel θ (P.bat ⊗ₒ v)) =
      d.raw.sub ((tRight v).sub P.cut) := by
  rw [fuse_prekernel _ co _ _ _ _ _ (m.right_exact _)]
  change (d.z.map ((b.inFun co).map (ferry X P.bat v).hom) ≫ₐ (p.extend v).hom).push _ = _
  erw [Mor.seq_push, ← d.hz.exact.sub_push,
    ferry_cyl (m.right_exact _) (m.right_exact _),
    ← ModFun.seq_cyl _ d.hz.exact v (m.right_exact _)]
  erw [p.cyl_extend v (d.m.right_exact _)]
  rw [match', d.raw.cyl_sub v _ (tRight_exact _) d.hr.exact]

variable [Law.EnvelopeAPI] {χ : e.cat → ℝ}

private lemma fuse_sound (hb : b.Sound χ) (hi : (b.inFun co).toAF.Exact)
    (spark : Spark e.action e.price χ)
    (match' : b.matched co θ d P p) (bat : len A P.bat = 1) :
    (b.fuse co d P p).Sound θ χ where
  charge := spark.charge
  charge_bound := spark.bound
  battery := bat
  loc := hb.loc.seq_one d.hz
  raw := d.hr
  cohom := fun _ _ _ _ _ t => d.hz.exact.map_exact (hb.cohom t)
  bound Y := (d.hz.len_eq _).le.trans (hb.bound Y)
  value h := (hb.value h).trans (d.hz.len_eq _).symm
  defect {Y} h := by
    apply le_trans _ (hb.defect h)
    let f := b.d.app (e.cat.pack Y)
    change len d.env (d.z.map f).range.quot ≤ len b.env f.range.quot
    have k : (len d.env).sb (d.z.map f).range = (len b.env).sb f.range := d.hz.rk_eq _
    refine le_of_add_le_add_left (a := (len d.env).sb (d.z.map f).range) ?_
    rw [Length.sb_add_quot, k, Length.sb_add_quot, d.hz.len_eq]
  kernel := b.kernel co θ d P p match' hb.real.measured
  amplify B _ U := by
    rw [fuse_score _ _ _ _ _ hi, fuse_score _ _ _ _ _ hi]
    exact d.score_amp hi p B U

end Engine.Bend

variable [Abel A] [Measured A]

/-- Splicing is available for wire realizations into a joint bend. -/
@[expose] public def HasSplicing (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [Measured C] {T : ActionA C A},
    T.Coherent → T.IsRealizable →
    ∀ (i : ModFun (regular A) T) (hi : i.toAF.Scales 1), Splice hi

namespace Engine

public theorem Good.fired [TensorMeasured A] [Law.EnvelopeAPI]
    (join : Law.JoinPrinciple A) (splice : HasSplicing A)
    {s : Format} {e : Engine A s} (ge : e.Good)
    {χ} (spark : Spark e.action e.price χ) {X : A} (θ : e.Theta X) :
    Fired θ χ := by
  obtain ⟨b, hb⟩ := ge.bend join spark
  have hre : e.real.Scales 1 :=
    ge.length ▸ ge.real.measured.left_scales e.one
  have hi : (b.inFun ge.coeffCoh).toAF.Scales 1 := hre.seq_one hb.loc
  have sp : Splice hi := splice hb.coherent hb.real _ hi
  intro ι _ v U r ok ε pos
  obtain ⟨d, B, p, bat, ⟨cut, mat⟩, good⟩ :=
    sp.offer hb.real.measured (b.mask ge.coeffCoh θ) ok pos
  let P : Program X := ⟨B, cut⟩
  refine ⟨_, b.fuse_sound ge.coeffCoh θ d P p hb hi.exact spark mat bat, fun j => ?_⟩
  rw [Bend.fuse_score _ _ _ _ _ hi.exact]
  exact good j

end Engine
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
