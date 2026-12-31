module

public import OAI.NumberTheory.Langlands.Meter.LabelSpectate
public import OAI.NumberTheory.Langlands.CocyclePrebalance

/-!
# Anchored splitting

Any cocycle on a mass-one wire splits after introducing that wire
as a spectator. If it is first amplified and gauged by a Haar mask,
the resulting splitting label is fresh.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Meter

open MeasureTheory.Langlands
open scoped Ac
open _root_.MeasureTheory Ctx

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y : C}
  {G : Type} [Group G] [MeasurableSpace G]

variable (h : S.mass X = 1) (p : S.Label (X ⊗ₒ X) G)

section
variable [MeasurableInv G] [MeasurableMul₂ G]

/-- Splitting label after introducing a spectator. -/
abbrev anchored : (S.spectate X h).Label X G :=
  p⁻¹


variable {p}

theorem anchored_split (hp : S.IsCocycle X p) :
    (p.anchored h).Sep (p.anchored h) ∧
    (S.spectateEmb X h).label p = (p.anchored h).edge := by
  have a : ((p.anchored h).cyl X).unspectate = (p.cyl12 X)⁻¹ := by
    rw [unspectate_cyl]; exact p.push_inv _
  have b : ((p.anchored h).lcyl X).unspectate = (p.cyl13 X)⁻¹ := by
    rw [unspectate_lcyl]; exact p.push_inv _
  have m := HasMul.inv_left hp.triangle
  constructor
  · change ((p.anchored h).cyl X).unspectate.Commute ((p.anchored h).lcyl X).unspectate
    rw [a,b]
    exact m.joint.commute.inv_right
  · change ((S.spectateEmb X h).label p).unspectate =
      ((p.anchored h).cyl X).unspectate * ((p.anchored h).lcyl X).unspectate⁻¹
    rw [a,b,unspectate_label, inv_inv, m.eq]

variable [S.Complete] [StandardBorelSpace G]

private theorem sep_edge_place {α : Type*} {X Z : Ctx α} (e : X.Emb Z)
    (L : α → C) (u : S.Label (X.eval L) G) (hu : u.Sep u) :
    (u.place e L).Sep (u.place e L) ∧
      u.edge.place (e.pair e) L = (u.place e L).edge := by
  unfold Sep edge cross
  rw [← place_cyl L u e e, ← place_lcyl L u e e]
  constructor
  · exact Commute.push _ hu
  · unfold place
    conv_rhs => rw [← push_inv]
    exact (hu.joint.inv_right).push_mul _


theorem Sep.edge_amplify {u : S.Label X G} (hu : u.Sep u) (Y : C) :
    (u.cyl Y).Sep (u.cyl Y) ∧ u.edge.amplify Y = (u.cyl Y).edge := by
  have h := sep_edge_place (Emb.inl (leaf X) (leaf Y)) id u hu
  rw [place_inl] at h
  exact h

theorem Sep.edge_gauge {u a : S.Label X G}
    (uu : u.Sep u) (oa : a.OpenSep) (h : a.Commute u) :
    (a * u).Sep (a * u) ∧ u.edge.gauge a a = (a * u).edge := by
  have aa : (a.cyl X).Commute (a.lcyl X) := oa a
  have au : (a.cyl X).Commute (u.lcyl X) := oa u
  have ua : (u.cyl X).Commute (a.lcyl X) := (oa u).symm
  unfold Sep at uu
  have hx : (a * u).cyl X = a.cyl X * u.cyl X := h.joint.push_mul _
  have hy : (a * u).lcyl X = a.lcyl X * u.lcyl X := h.joint.push_mul _
  have hu : (a.cyl X).Commute (u.cyl X) := h.push _
  have hv : (a.lcyl X).Commute (u.lcyl X) := h.push _
  have h1 := aa.mul_left ua hu.joint
  have h2 := au.mul_left uu hu.joint
  unfold Sep edge gauge cross
  rw [hx, hy,
    ← hu.assoc uu.inv_right au.inv_right,
    h2.inv_right.assoc hv.symm.inv_left.inv_right h1.inv_right, hv.mul.inv.eq]
  exact ⟨h1.mul_right h2 hv.joint, rfl⟩


end

section
variable [MeasurableInv G] [MeasurableMul₂ G]

abbrev masked (v : S.Label Y G) : (S.spectate X h).Label (X ⊗ₒ Y) G :=
  (S.spectateEmb X h).label (v.lcyl X) * (p.anchored h).cyl Y

variable {p} [S.Independent]

omit [MeasurableMul₂ G] in
theorem commute_masked (v : S.Label Y G) :
    ((S.spectateEmb X h).label (v.lcyl X)).Commute ((p.anchored h).cyl Y) := by
  rw [WireSys.Emb.label_lcyl]
  exact Commute.symm (openSep_spectate h v (p.anchored h)).symm

theorem masked_split [S.Complete] [StandardBorelSpace G]
    (hp : S.IsCocycle X p) (v : S.Label Y G) :
    (p.masked h v).Sep (p.masked h v) ∧
    (S.spectateEmb X h).label (p.prebalance v) = (p.masked h v).edge := by
  obtain ⟨s,e⟩ := anchored_split h hp
  obtain ⟨s',e'⟩ := s.edge_amplify Y
  have he : (S.spectateEmb X h).label (p.amplify Y) = ((p.anchored h).cyl Y).edge := by
    rw [← e', ← e]
    exact (S.spectateEmb X h).label_place ..
  rw [prebalance, WireSys.Emb.label_gauge _ (p.gaugeable_amplify v), he]
  exact s'.edge_gauge (openSep_spectate h _) (commute_masked h v)

end

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [StandardBorelSpace G]
  [S.Complete] [S.Independent]

theorem fresh_masked {v : S.Label Y G} (hv : v.law = haarProb G)
    (hy : 0 < S.mass Y) : (p.masked h v).Fresh := by
  let a := (S.spectateEmb X h).label v
  have oa : a.OpenSep := openSep_spectate h v
  have fa : a.Fresh := fresh_spectate h v
  have la : a.law = haarProb G := by
    change a.unspectate.law = _
    rw [unspectate_label, lcyl_law v (by rw [h]; norm_num), hv]
  have e : (a.cyl X * (p.anchored h).lcyl Y).iso (tBraid ..) = p.masked h v := by
    calc
      _ = (a.cyl X).iso (tBraid ..) * ((p.anchored h).lcyl Y).iso (tBraid ..) :=
        (oa (p.anchored h)).joint.push_mul _
      _ = _ := by rw [iso_braid_cyl, iso_braid_lcyl, masked, WireSys.Emb.label_lcyl]
  rw [← e]
  intro Z B _ _ n hz hn
  exact Fresh.iso (fa.mask oa la (by simpa) (p.anchored h) (by simp [h])) (tBraid Y X) hz hn

end OAI.NumberTheory.Langlands.Meter
