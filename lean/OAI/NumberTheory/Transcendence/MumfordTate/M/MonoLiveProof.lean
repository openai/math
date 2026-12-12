module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoCanvas
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoSlit
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Lowest
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds

/-!
# Liveness in both parities

If meridians act trivially on the relative system, they also act
trivially on absolute fiber cohomology, by using nondegeneracy of
the ambient cup pairing. This yields extension from a good fiber
on the pencil across the punctured pencil. By weights (and
smoothness of the pencil) we can fill the punctures, so all
classes are ambient. But we have a bright mark, forcing nonambient
classes!
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Betti Cell Geo Function Set

namespace TameFamily

variable {F : Farm} {G : TameFamily F}

local notation "base" => Sp.pt (RingHom.id ℂ)

/-! ### Filling the punctures by weights -/

lemma Canvas.point_bijective (D : G.Canvas) (n : ℤ) :
    Bijective (pullH ℚ D.point n) := by
  have q := G.packet.fst_range_univ G.s
  have b := G.sharpPencil.total n
  have c := pullH_bijective ℚ _ (isHomeomorph_subRep _ _
    (G.packet.fst_embedding G.s) q) n
  have d : Bijective (pullH ℚ (subVal (G.packet.Z G.s univ)) n) :=
    (c.of_comp_iff' _).mp (by rw [← LinearMap.coe_comp,← pullH_comp]; exact b)
  rw [show D.point = (subVal _).comp (subRep _ _ D.image) from rfl,pullH_comp]
  exact (pullH_bijective ℚ _ (isHomeomorph_subRep _ _ D.emb _) n).comp d

section

variable [Lowest] [Mixed]

private lemma weight_fill {X U T : SchFT ℂ}
    [Smooth X.π] [IsQuasiProjective X.π]
    [Smooth T.π] [IsProjective T.π]
    (j : U ⟶ X) [IsOpenImmersion j.hom] (i : T ⟶ U)
    (n : ℤ) (x : cohom ℚ U.ratPt n) :
    ∃ y, pullH ℚ ((i ≫ j).an base) n y = pullH ℚ (i.an base) n x := by
  obtain ⟨x,rfl⟩ := (singleB base ℚ n U).surjective x
  have m := map_W_pullB ℚ (.id ℂ) n (singleMap i) n
  rw [projective_W_top _ _ T le_rfl, inf_top_eq] at m
  obtain ⟨u,hu,e⟩ := m.ge (LinearMap.mem_range_self _ x)
  obtain ⟨y,rfl⟩ := Lowest.qp _ j ℚ n hu
  refine ⟨singleB base ℚ n X y,?_⟩
  rw [SFT.comp_an,pullH_comp_apply,← singleB_pullB,← singleB_pullB,e,singleB_pullB]

lemma fill {a : G.good} {J : Set ℂ} (h : J.Finite)
    (ha : G.packet.Over G.s (univ \ J) a)
    (n : ℤ) (x : cohom ℚ (G.packet.Z G.s (univ \ J)) n) :
    ∃ y, pullH ℚ (subVal (G.Y a)) n y = ha.eval n x := by
  obtain ⟨D⟩ := G.canvas_exists
  let z := a.1.2
  obtain ⟨i,hi⟩ := D.lift h (z := z) ha.mem.2
  have im : range (D.point.comp ((D.inc z).an base)) = G.Y a := by
    rw [D.inc_image,ha.base_eq]
    rfl
  let u := subRep _ _ (D.open_image h)
  let t := subRep _ _ im
  have w : (Support.inc ha.subset).comp t = u.comp (i.an base) := by
    refine ContinuousMap.ext fun b => Subtype.ext ?_
    have e := congrArg (fun f => D.point.comp (SFT.Hom.an f base)) hi
    rw [SFT.comp_an] at e
    exact DFunLike.congr_fun e.symm b
  have := D.smooth
  have := D.quasi
  have := D.regular z (ha.base_eq.symm ▸ a.2)
  have := D.projective z
  obtain ⟨y,e⟩ := weight_fill (D.j h) i n (pullH ℚ u n x)
  obtain ⟨y,rfl⟩ := (D.point_bijective n).2 y
  rw [hi,← pullH_comp_apply,← pullH_comp_apply] at e
  refine ⟨y,(pullH_bijective ℚ t (isHomeomorph_subRep _ _ (D.inc_emb z) im) n).1 ?_⟩
  unfold VanPacket.Over.eval
  erw [← pullH_comp_apply, ← pullH_comp_apply, w]
  exact e

end

/-! ### Middle fiber and monodromy -/

variable {a b : G.good}

lemma tr_δ (p : Path a b) (y : cohom ℚ (G.Y a) F.r) :
    G.packet.tr ℚ F.d (.mk p) (G.δ ℚ a y) =
      G.δ ℚ b (pullH ℚ (G.packet.route p) F.r y) :=
  G.packet.tr_δ ℚ _ p F.up y

lemma Rich.all (r : G.Rich ℚ a) (b : G.good) : G.Rich ℚ b := by
  have := G.connected_good
  let p := PathConnectedSpace.somePath a b
  intro y hy h
  obtain ⟨y,rfl⟩ := (G.packet.bijective_pullH_route ℚ F.r p).2 y
  have δ : G.δ ℚ a y = 0 := by
    apply (G.packet.tr ℚ F.d (.mk p)).injective
    rw [map_zero,tr_δ,hy]
  suffices y = 0 by rw [this,map_zero]
  apply r y δ
  intro x hx
  apply (G.packet.bijective_pullH_route ℚ F.top p).1
  rw [map_zero,pullH_cupH]
  exact h _ (by rw [← tr_δ,hx,map_zero])

lemma Rich.trivial_return (r : G.Rich ℚ a) (d : G.Dial ℚ)
    (p : Path a a) (h : ∀ x, G.packet.tr ℚ F.d (.mk p) x = x)
    (y : cohom ℚ (G.Y a) F.r) :
    pullH ℚ (G.packet.route p) F.r y = y := by
  refine sub_eq_zero.mp (r _ (by rw [map_sub,← tr_δ,h,sub_self]) ?_)
  intro x hx
  have ix : pullH ℚ (G.packet.route p) F.r x = x := by
    obtain ⟨z,rfl⟩ := (exact_pullH_δH ℚ _ F.up x).mp hx
    exact G.packet.pullH_route_total ..
  rw [map_sub,sub_eq_zero]
  apply (d.log a).injective
  rw [← d.log_route p (cupH _ x y),pullH_cupH,ix]

lemma Rich.live [Lowest] [Mixed]
    (r : G.Rich ℚ a) (d : G.Dial ℚ) {y : cohom ℚ (G.Y a) F.r}
    (ne : G.δ ℚ a y ≠ 0) : G.sharpPencil.Live := by
  let P := G.sharpPencil
  rcases P.alternative F.r (fun b => (r.all b).trivial_return d) with live|win
  · exact live
  obtain ⟨b,hb⟩ := P.exists_over .univ univ_nonempty
  let p := (P.joined.joined a b).some
  obtain ⟨x,ex⟩ := win b hb (pullH ℚ (G.packet.route p) F.r y)
  obtain ⟨z,ez⟩ := fill P.finite (P.avoid hb) _ x
  apply (ne _).elim
  apply (G.packet.tr ℚ F.d (.mk p)).injective
  erw [tr_δ, map_zero]
  exact (exact_pullH_δH ℚ _ F.up _).mpr ⟨z,ez.trans ex⟩

end TameFamily

theorem FarmLive.assemblyStep [AnRegular] [Poincare]
    [Cube.BettiPair] [Survival] [Lowest] [Mixed] (hr : RichRestriction) :
    FarmLive := by
  intro F G curves v
  obtain ⟨T,⟨-,c,-,h⟩,-⟩ := TameFamily.Ticket.exists_capturing curves
    ⟨2,Nat.prime_two⟩ (x := G.path_good.nonempty.to_subtype.some)
    (n := 0) (fun _ => .refl _)
  obtain ⟨d,-⟩ := T.dials hr v
  exact (T.start.rich G.hostRat hr).live d
    (T.start.W_ne_zero G.hostRat hr d c h)

end OAI.NumberTheory.Transcendence.MumfordTate.M
