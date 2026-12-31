module

public import OAI.NumberTheory.Langlands.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData.Silk
public import OAI.NumberTheory.Langlands.Carmine
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetImprint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Key
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery

/-! # Infinite-lift ticket

Follows `Stile/Ticket`, using prescribed lifts instead of the carrier.
This way the page basis read off in the raw atlas may use the same full
matrices as the join.
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space Race Profile VertexData Baton

variable {R : Roster} {S : Shape R} {l m s : ℕ∞} (k : S.Fits m l)
    (i : R.I) (j : (S.profile i).Leg)
    {A B : R.Alg} {w : List (Step R.n R.E)}
    (hw : (S.profile i).word = w) (hs : S.throttle m = s)

local notation "Y" => List.get (Profile.word (S.profile i)) j

abbrev lace (x : S.atlas ⊤ A) (t) :=
  (VertexData.map (R.unjet A) (x i)).silk j t

private lemma map₂ {n} {E : Type} {P : Profile n E} {A B C : Type}
    [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (x : P.VertexData A) :
    VertexData.map (g.comp f) x = VertexData.map g (VertexData.map f x) := rfl

lemma map_lace (φ : A ⟶ B) (x : S.atlas ⊤ A) (t) :
    MatUnit.map (Ghost.map φ.hom.toRingHom) (lace i j x t) =
      lace i j ((S.atlas ⊤).map φ x) t := by
  rw [lace,map_silk]
  have h : (WittVector.map φ.hom.toRingHom).comp (R.unjet A) =
      (R.unjet B).comp (R.jetMap ⊤ φ) := RingHom.ext (R.map_unjet φ)
  rw [← map₂, h, map₂]; rfl

lemma lace_step [PerfectRing A R.p] (x : S.atlas ⊤ A) (t) :
    lat.lattice (((S.voyage k i hw).app ((S.forget le_top).app x)).path.v (post j t).val
        (Y).factor) = Lat.ofFrame (lace i j x t) := by
  subst w
  rw [voyage_id,comp_app,←comp_app (f:=S.forget _), ← S.cross_run k S.fits_max le_top le_top]
  change lat.lattice (((S.run S.fits_max ≫ S.locate ⊤ i).app x).v _ _) = _
  rw [locate_top,Chain.pt_v]
  exact (lat.lattice_pt _).trans (silk_steps ..)

private lemma tinct_diag (hy : (Y).rank = 1) (a : (S.gd 1).arr A) :
    (S.tinct i j (Y).factor (Y).down).fn a =
      (if (Y).down then (S.pane i (.inl j) (Y).factor).src
        else (S.pane i (.inl j) (Y).factor).dst).mat a (Y).zeroIdx (Y).zeroIdx := by
  let w := S.pane i (.inl j) (Y).factor
  have d := Step.det_block_one (X := fun _ => w.src.mat a) hy
  cases e : (Y).down <;> rw [e] at d
  · exact d.trans (w.match_diag a Iff.rfl)
  · exact d

private lemma lace_jet (x : S.FullMat A) (t) :
    MatUnit.map (Ghost.map (core.proj R.p A).hom.toRingHom) ((x i).silk j t) =
      lace i j (jet ⊤ x) t := by
  rw [map_silk]
  change _ = (VertexData.map _ (VertexData.map JetRing.of (x i))).silk j t
  rw [← map₂]
  rw [show (R.unjet A).comp JetRing.of = _ from RingHom.ext (R.unjet_of (A:=A))]

-- Bookkeeping from Stile/Ticket.
private lemma runLace {U V : MatUnit R.n (Ghost R.p (R.Coord A))}
    {g b : Gauge R.n R.E (WittVector R.p (R.Coord A))}
    {e : R.E} (eq : emit g e * U = V * emit b e) :
    let π := (core.proj R.p A).hom.toRingHom
    let f := MatUnit.map (Ghost.map (p:=R.p) π) (n:=R.n)
    let g' := Gauge.map (Ghost.map π) (emit g)
    ∃ m, g' e * f U = f V * MatUnit.map (algebraMap (WittVector R.p A) _) m ∧
      ∀ u v, R.redMat e (Gauge.map JetRing.of b) u v =
        WittVector.constantCoeff (m.val u v) := by
  intro π f g'
  refine ⟨Gauge.map (WittVector.map π) b e, ?_, ?_⟩
  · change f (emit g e) * f U = f V * emit (Gauge.map (WittVector.map π) b) e
    rw [←map_mul, eq, map_mul, ←map_emit]
    rfl
  · intro u v
    change π (JetRing.residue (l:=1) zero_lt_one (JetRing.of _)) = π _
    rw [JetRing.residue_of]
    rfl

variable [PerfectRing A R.p]

abbrev printLace (a : (S.gd l).arr A) :=
  isoJet.Imprint ((isoJet.F R.p R.k R.n s 1 R.σ).app
    ((S.voyageMap k i hw hs).arr.app a).val.1)

private lemma mark {a : (S.gd l).arr A} {g : Pilot R A}
    (e : Pilot.signal _ g = (S.wire k).arr.app ((S.widen k).arr.app a)) :
    printLace k i hw hs a (Gauge.map (Ghost.map (core.proj ..).hom.toRingHom)
      (emit (twistW R A (g i)))) := by
  subst w s
  unfold printLace
  change isoJet.Imprint ((isoJet.F ..).app
    (((S.wire k).arr.app ((S.widen k).arr.app a)) i)) _
  rw [← e]
  change isoJet.Imprint ((isoJet.F ..).app ((isoJet ..).map _
    (isoJet.wjet _ (g i)))) _
  rw [Hom.naturality]
  apply isoJet.Imprint.map
  rw [isoJet.wjet, isoJet.F_pt,emit_twistW]
  exact ⟨_, (isoJet.ofGauge_pt ..).symm⟩


lemma lace_ticket (hy : (Y).rank = 1) (one : 1 ≤ l)
    {x z : S.atlas ⊤ A} {a} (e : (S.gd l).Edge a ((S.forget le_top).app x) ((S.forget le_top).app z)) :
    ∃ g b, printLace k i hw hs a g ∧
      g (Y).factor * lace i j x (Y).down =
        lace i j z (Y).down * MatUnit.map (algebraMap (WittVector R.p A) _) b ∧
      (S.tinct i j (Y).factor (Y).down).fn ((S.forgetMap one).arr.app a) =
        WittVector.constantCoeff (b.val (Y).zeroIdx (Y).zeroIdx) := by
  obtain ⟨x,rfl⟩ := jet_surj (by simp) x
  obtain ⟨z,rfl⟩ := jet_surj (by simp) z
  rw [forgetJet,forgetJet] at e
  obtain ⟨g,r,t⟩ := Talon.provide (a := (S.widen k).arr.app a) e.src.symm e.tgt.symm
  have actor : ((S.forgetMap one).arr.app a).actor = token 1 r := by
    have hm : 1 ≤ m := by simpa using Order.succ_le_of_lt k.pos
    rw [←lower_token r hm]
    obtain ⟨r',x',rfl⟩ := arrow_surj k.right_pos a
    rw [← (Talon.widen k x' r').unique t,lower_token]
    exact lower_token ..
  obtain ⟨b,u,v⟩ := runLace (silk_move j (t.book.sends i) (Y).down)
  rw [← lace_jet,← lace_jet,tinct_diag i j hy]
  refine ⟨_, b, mark k i hw hs t.wire, u, Eq.trans ?_ (v _ _)⟩
  split
  · change R.redMat _ ((S.srcLead i (.inl j)).act _) _ _ = _
    erw [actor]; rfl
  · change R.redMat _ ((S.dstLead i (.inl j)).act _) _ _ = _
    erw [actor]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
