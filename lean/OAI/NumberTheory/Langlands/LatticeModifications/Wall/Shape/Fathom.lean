module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Stile.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.SeatWind
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Key
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Passport.Pillar

/-! # Coin casting

Measure the residual price on every scaled seat, via comparison of
traffic quotient residue and the raw vertex coin. We imitate Stile.ticket
for arbitrary vertex and factor. Two of its short private helpers (mark,pass)
are repeated here; could publicize them there on refactor.
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Fathom

open AG Space Race Profile VertexData Baton Stile

variable {R : Roster} {S : Shape R} {l : ℕ∞} (h : S.Fits 1 l)
    (i : R.I) {A : R.Alg} [PerfectRing A R.p]

private lemma mark {a : (S.gd l).arr A} {g : Pilot R A}
    (e : Pilot.signal _ g = (S.wire h).arr.app ((S.widen h).arr.app a)) :
    Stile.Mark h i a (Gauge.map (Ghost.map (core.proj ..).hom.toRingHom)
      (emit (twistW R A (g i)))) := by
  unfold Stile.Mark
  change isoJet.Imprint ((isoJet.F ..).app
    (((S.wire h).arr.app ((S.widen h).arr.app a)) i)) _
  rw [← e]
  change isoJet.Imprint ((isoJet.F ..).app ((isoJet ..).map _
    (isoJet.wjet _ (g i)))) _
  rw [Hom.naturality]
  apply isoJet.Imprint.map
  rw [isoJet.wjet, isoJet.F_pt,emit_twistW]
  exact ⟨_, (isoJet.ofGauge_pt ..).symm⟩

omit [PerfectRing A R.p] in
private lemma pass {U V : MatUnit R.n (Ghost R.p (R.Coord A))}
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

omit [PerfectRing A R.p] in
lemma payLead {x y : S.FullMat A} {g r}
    (v : Voucher 1 x y g r) (j) :
    (S.vertexLead i j).act (token 1 r) =
      Gauge.trunc 1 ((r i).atV (twistW R A (g i)) j) := by
  cases j using Fin.cases
  · change twist R 1 A (Gauge.trunc 1 (r i).close) = Gauge.trunc 1 (twistW R A (g i))
    rw [map_twistW_jet,v.final]
  · rfl

variable (j : (S.profile i).Vertex) (z : R.E)

lemma tokenPay {x y : S.atlas l A} {a} (e : (S.gd l).Edge a x y) :
    ∃ g, Stile.Mark h i a g ∧
      Moves (g z) ((dress h i x).walker j z) ((dress h i y).walker j z)
        ((S.vertexCoin i j z).mat ((S.forgetMap h.le).arr.app a)) := by
  obtain ⟨g,r,t⟩ := Talon.provide (a := (S.widen h).arr.app a)
    ((S.of_carrier h.right_pos x).trans e.src.symm)
    ((S.of_carrier h.right_pos y).trans e.tgt.symm)
  have actor : ((S.forgetMap h.le).arr.app a).actor = token 1 r := by
    obtain ⟨r',x',rfl⟩ := arrow_surj h.right_pos a
    exact (lower_token ..).trans ((Talon.widen h x' r').unique t)
  refine ⟨_, mark h i t.wire, ?_⟩
  unfold dress
  rw [← map_walker, ← map_walker]
  change Moves _ _ _ (R.redMat _ ((S.vertexLead i j).act _))
  erw [actor,payLead i t.book]
  exact pass (congrFun ((t.book.sends i).arrives j).symm z)

section
variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
    {ι : Type} [Fintype ι] [DecidableEq ι] (c : G.Coin ι)

def round : G.Pane (fun _ : ι => True) where
  src := c
  dst := c
  src_zero _ _ _ _ h := absurd trivial h
  dst_zero _ _ h := absurd trivial h
  match_diag _ _ _ _ := rfl

lemma bevel : Nonempty (c.eqc ≅ (round c).high.eqc) := by
  let m : c.eqc ⟶ (round c).high.eqc := {
    hom := QC.Hom.mk' (fun _ => ⟨⟨fun v i => v i, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
      (fun _ _ _ => rfl)
    app_act {_ _ _ g} _ v := by
      funext i
      change ∑ j, c.mat g i.val j * v j =
        ∑ j : {_j : ι // True}, c.mat g i.val j.val * v j.val
      symm
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => trivial)) _ _ (fun _ => rfl) }
  have : IsIso m.hom :=
    QC.isIso_of_app_bijective _ fun _ _ =>
    ⟨fun _ _ e => funext fun j => congrFun e ⟨j,trivial⟩,fun v => ⟨fun i => v ⟨i,trivial⟩,rfl⟩⟩
  exact ⟨EQC.mkIso (asIso m.hom) m.app_act⟩
end

open uAtlas

variable {t : S.ret 1 i ⟶ lat R.p R.k R.n} (s : VertexSeat t z (lat.universal R.p R.k R.n))

include s in
lemma sectionSeat :
    ∃ (j : (S.profile i).Vertex) (d : ℤ), ∀ {A : R.Alg} [PerfectRing A R.p]
      (x : S.atlas l A),
      (lat.universal R.p R.k R.n).atPt (t.app ((S.run h ≫ S.slot 1 i).app x)) =
        Lat.ofFrame (height d * (dress h i x).walker j z) := by
  obtain ⟨m,d,e⟩ := s
  refine ⟨⟨min m (S.profile i).word.length,by omega⟩,d,?_⟩
  intro A _ x
  rw [e,frame_height]
  congr 1
  change lat.lattice (((S.run h ≫ S.locate 1 i).app x).v m z) = _
  rw [dress_steps, Chain.pt_v]
  let c := (dress h i x).steps
  have q : c.v m = c.v (min m (S.profile i).word.length) := by
    rcases le_total m (S.profile i).word.length with hm|hm
    · rw [min_eq_left hm]
    · rw [min_eq_right hm,Path.v_length,Path.v_last _ _ hm]
  rw [q]
  exact (lat.lattice_pt _).trans
    (congrFun (steps_v (dress h i x) ⟨min m (S.profile i).word.length,by omega⟩) z)

section
open GhostSystem.Lat
variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {Y Z : Space k} [PerfectLocal p Y] [PerfectLocal p Z] {G : GD Y} {H : GD Z}
    [PerfectLocal p G.arr] [PerfectLocal p H.arr] {a : Y ⟶ lat p k n} {b : Z ⟶ Y}

lemma bevelPay (P : Passport (lat.universal p k n) ((lat.universal p k n).shrink 1) a G)
    (w : H.Map G b) (c : H.Coin (Fin n)) (T : P.Pillar w (round c).high) :
    Nonempty (c.eqc ≅ (EQC.pull w).obj (P.descend (lat.universal p k n).down_shrink.le)) := by
  refine Nonempty.map2 (fun a b => a ≪≫ b) (bevel c)
    (T.nonempty_iso (lat.universal p k n).down_shrink.le ?_)
  simp
  exact lat.hasRank_red p k n
end

public theorem vertexPay :
    ∃ j, Nonempty ((EQC.pull (S.forgetMap h.le)).obj (S.vertexCoin i j z).eqc ≅
      (EQC.pull (pathMap h i)).obj (seatWind (S.room 1 i) s)) := by
  obtain ⟨j,d,e⟩ := sectionSeat h i z s
  refine ⟨j,?_⟩
  let c := (S.vertexCoin i j z).pull (S.forgetMap h.le)
  let P := vertexPassport (S.room 1 i) (S.room 1 i).pos_one s (seat_down s)
    (d := 1) (by simp) (by simp)
  let T : P.Pillar (pathMap h i) (round c).high := {
    frame x := height d * (dress h i x).walker j z
    top x := e x
    erase _ _ hn := absurd trivial hn
    map f x := by rw [map_mul,map_height,← dress_map, ← map_walker]; rfl
    move he := by
      obtain ⟨g,m,b,E,H⟩ := tokenPay h i j z he
      exact ⟨_,b,⟨g,m,rfl⟩,by rw [←mul_assoc, ←height_mul_comm,mul_assoc,E,mul_assoc],
        fun u v => H u v⟩ }
  rw [← GD.Coin.pull_eqc, seatWind]
  exact bevelPay _ _ _ T

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Fathom
