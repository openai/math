module
-- OAI.NumberTheory.EllipticRank changes: station/grid.
public import OAI.NumberTheory.RankCircuits.Glaze.Action
public import OAI.NumberTheory.RankCircuits.Glaze.Prismatic
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station
open Params Classical NSA Growth HX Glaze
set_option synthInstance.maxSize 4096
variable (z : Station)

@[internal] def sunset : z.realGrid := ★[k := z.kit](forth k)
@[internal] def sunrise : z.realGrid := ★[k := z.kit](back k)

lemma sunset_off (i j : z.coords) (h : ifst i ≠ ifst j) : z.sunset i j = 0 := by
  standardize with h; exact forth_off _ _ _ h

lemma rise_set : z.sunrise * z.sunset = 1 := by
  zstd z; exact back_forth _

lemma set_rise : z.sunset * z.sunrise = 1 := by
  zstd z; exact forth_back _

@[internal] def exposed (A : z.mat) : z.realGrid := ★(render A)

lemma exposed_mul (A B : z.mat) :
    z.exposed (A*B) = z.exposed A * z.exposed B := by
  zstd z; exact render_mul kit A B

@[internal] def bottled (A : z.mat) : z.realGrid := z.sunrise * z.exposed A * z.sunset

lemma bottled_mul (A B : z.mat) :
    z.bottled (A*B) = z.bottled A * z.bottled B := by
  rw [bottled,bottled,bottled,exposed_mul]
  zstd z
  classical
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (forth kit) (back kit),forth_back,Matrix.one_mul]

lemma gloss_table {A : z.mat} (h : z.OK A) :
    z.gloss (z.table A) = z.bottled A := by
  zstd z with h
  obtain ⟨M,e,v⟩ := ruler_back kit _ h
  rw [kit.table_eq v]; exact e

lemma bottled_track {A : z.mat} (h : z.OK A) :
    ∃ M, z.gloss M = z.bottled A ∧ z.strut M = z.track A :=
  ⟨_,z.gloss_table h,z.grid.strut_table h⟩

private lemma dglog_nn : 0 ≤ hlog z.k.dg := by
  have h := z.k.dg_ge
  standardize with h
  exact Real.log_nonneg h

namespace Scope
variable {z} (p : z.Scope) {o : Obs z.G}

lemma tender_set : p.Tender o z.sunset :=
  ⟨z.k.kitCost z.kit + hlog z.k.dg,by trop [z.dglog_nn], by trop [z.fits.kit,z.fits.log_dg],
    by zstd z; exact guard_forth _⟩

lemma tender_rise : p.Tender o z.sunrise :=
  ⟨z.k.kitCost z.kit + hlog z.k.dg,by trop [z.dglog_nn], by trop [z.fits.kit,z.fits.log_dg],
    by zstd z; exact guard_back _⟩

lemma tender_bottled {A} (a : p.Tender o (z.exposed A)) : p.Tender o (z.bottled A) :=
  (p.tender_rise.mul a).mul p.tender_set

lemma tender_scalar {b} (t : z.k.home b / z.n ≺ₐ[o.q.v] p.w) :
    p.Tender o (z.bottled (z.scalar b)) := by
  have n : 0 ≤ z.k.home b := by standardize; exact house_nonneg _
  apply p.tender_bottled
  exact ⟨z.k.home b + hlog z.k.dg, by trop [z.dglog_nn], by trop [z.fits.log_dg],
    by zstd z; exact render_scalar _⟩

lemma dawn_dusk : p.project z.sunrise * p.project z.sunset = 1 := by
  rw [← p.project_mul p.tender_rise p.tender_set,rise_set,project_one]

lemma dusk_dawn : p.project z.sunset * p.project z.sunrise = 1 := by
  rw [← p.project_mul p.tender_set p.tender_rise,set_rise,project_one]

/-- Basis→embedding action. -/
def dusk : (z.V p.w).Aut :=
  ⟨p.project z.sunset, Hom.bijective_of_inverse (p.project z.sunrise)
    (by intro x; rw [← Hom.mul_apply,p.dawn_dusk,Hom.one_apply])
    (by intro x; rw [← Hom.mul_apply,p.dusk_dawn,Hom.one_apply])⟩

lemma dusk_hom : p.dusk.hom = p.project z.sunset := rfl

lemma dawn_hom : p.dusk.symm.hom = p.project z.sunrise := by
  ext x
  apply p.dusk.injective
  rw [HX.Obj.Iso.apply_symm_apply, dusk_hom, ← Hom.mul_apply,p.dusk_dawn,Hom.one_apply]

end Scope

abbrev windowScope {s} (h : Slot.Good z.u s) : z.Scope := ⟨s.mu, by trop⟩
variable {s : Slot} (hs : s.Good z.u) {o : Obs z.G} {A : z.mat}

include hs in
private lemma submerge (t : z.price A ≺ₐ[o.q.v] s.mu) :
    ∃ b : z.k.K, b ≠ 0 ∧ NF.Whole b ∧ z.OK (z.scalar b * A) ∧
      (NF.home b / z.n ≺ₐ[o.q.v] s.mu) ∧ (z.ht (z.scalar b * A) ≺ₐ[o.q.v] s.mu) := by
  obtain ⟨b,h1,h2,h3,h4,h5,h6⟩ :
      ∃ b : z.k.K, b ≠ 0 ∧ NF.Whole b ∧ z.OK (b • A) ∧
      0 ≤ NF.home b ∧
      NF.home b / z.n ≤ z.price A + 1/z.n ∧ z.ht (b • A) ≤ z.price A + 1/z.n := by
    unfold price
    rw [← add_div]
    zstd z
    obtain ⟨b,h⟩ := rowPrice_exists (lt_add_one (rowPrice A))
    exact ⟨b,h.ne,h.whole,h.integral,house_nonneg _,
      div_le_div_of_nonneg_right h.house (by positivity),
      div_le_div_of_nonneg_right h.row (by positivity)⟩
  refine ⟨b, ?_⟩
  rw [scalar_mul_matrix]
  exact ⟨h1,h2,h3,by trop,by trop⟩

variable (r : (z.windowScope hs).Reads o)
include r

private lemma ver_integral (h : z.OK A) (t : z.ht A ≺ₐ[o.q.v] s.mu)
    (a : (z.windowScope hs).Tender o (z.bottled A)) (x : (z.X s).El o) :
    z.ver s A x = (z.windowScope hs).project (z.bottled A) x := by
  let u := s.mu + z.ht A
  have live := z.live hs.1
  have w : z.Width u := by unfold u; trop
  have e : s.mu ≤ₐ[z.sharp.v] u := by unfold u; trop
  have g : z.Pass s.mu u A := ⟨(z.windowScope hs).width,w,h,by unfold u; trop⟩
  have k : z.vx s.mu u A x = z.vx s.mu u 1 ((z.windowScope hs).project (z.bottled A) x) := by
    obtain ⟨M,m,l⟩ := z.bottled_track h
    rw [← m] at a ⊢
    rw [← Zone.val_inj,z.vx_val g,z.vx_val (live.mu.pass w e),
      r.integral x a,l, z.track_one,act_id]
  rw [← Hom.id_apply (X := z.X s) x, ← z.ev_self live,
    ← Hom.comp_apply, ← z.ev_vx live g, Hom.comp_apply,
    k,← Hom.comp_apply, z.ev_vx live (live.mu.pass w e), z.ver_one live,
    Hom.id_comp,z.ev_self live,Hom.id_apply,Hom.id_apply]

lemma ver_project (t : z.price A ≺ₐ[o.q.v] s.mu)
    (a : (z.windowScope hs).Tender o (z.bottled A)) (x : (z.X s).El o) :
    z.ver s A x = (z.windowScope hs).project (z.bottled A) x := by
  obtain ⟨b,n,w,c,h,g⟩ := z.submerge hs t
  have l : z.ht (z.scalar b) ≺ₐ[o.q.v] s.mu := by trop [z.ht_scalar b]
  have k : z.Cheap (z.scalar b) := by trop [z.price_scalar w]
  have d := (z.windowScope hs).tender_scalar h
  have live := z.live hs.1
  apply (z.ver_scalar_bijective live k n).1
  rw [← Hom.comp_apply, ← z.ver_mul live k (by trop),
    z.ver_integral hs r c g (by rw [bottled_mul]; exact d.mul a),
    z.ver_integral hs r (z.ok_scalar w) l d,
    bottled_mul, r.mul x d a]

/-- Arch representation of vertical after basis change. -/
theorem dusk_ver (t : z.price A ≺ₐ[o.q.v] s.mu)
    (a : (z.windowScope hs).Tender o (z.exposed A)) (x : (z.X s).El o) :
    (z.windowScope hs).dusk (z.ver s A x) = (z.windowScope hs).project (z.exposed A) ((z.windowScope hs).dusk x) := by
  rw [z.ver_project hs r t ((z.windowScope hs).tender_bottled a), bottled,
    r.mul x ((z.windowScope hs).tender_rise.mul a) (z.windowScope hs).tender_set, r.mul _ (z.windowScope hs).tender_rise a,
    ← (z.windowScope hs).dawn_hom, ← (z.windowScope hs).dusk_hom, HX.Obj.Iso.apply_symm_apply]

end OAI.NumberTheory.RankCircuits.Square.Station
