module

public import OAI.NumberTheory.Langlands.WeilAtlas.Pin.Class

/-!
# Functoriality and relative classes in an atlas
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeilAtlas.Cut

open Langlands

variable {S : Site} {F G L : S.Obj}
  {a : Arrow F G} {b : GArrow G L} {f : GArrow F L} (d : Cut f a b)

include d

/-- Cosets from embeddings. -/
theorem reps :
    ∃ r : Exts a.base f.base → f.base.Gal,
      Function.Bijective (fun p : _ × _ => r p.1 * d.sub p.2) ∧
      ∀ e, (r e).toRingHom.comp b.base = e.val := by
  choose r hr using fun e : Exts a.base f.base =>
    f.gal.exists_post a.base b.base e.val d.base e.prop
  have eval (e g x) : (r e * d.sub g) (b.base x) = e.val x := by
    rw [RingHom.Gal.mul_apply, d.sub_apply, g.fix, hr]
  refine ⟨r, ⟨?_, ?_⟩, fun _ => RingHom.ext (hr _)⟩
  · rintro ⟨e, g⟩ ⟨e', g'⟩ (he : r e * _ = r e' * _)
    obtain rfl : e = e' := Subtype.ext (RingHom.ext fun x => by rw [← eval e g, he, eval])
    exact Prod.ext rfl (d.inj (mul_left_cancel he))
  · intro σ
    let e : Exts a.base f.base :=
      ⟨σ.toRingHom.comp b.base, by rw [RingHom.comp_assoc, d.base]; exact RingHom.ext σ.fix⟩
    let τ := (r e)⁻¹ * σ
    have hτ (x) : τ (b.base x) = b.base x := by
      dsimp only [τ]
      rw [RingHom.Gal.mul_apply, show σ (b.base x) = r e (b.base x) from (hr e x).symm,
          RingHom.Gal.inv_apply_apply]
    let g := RingHom.Gal.mk b.base τ.toRingEquiv hτ
    have hg : d.sub g = τ := RingHom.Gal.ext (d.sub_apply g)
    exact ⟨(e, g), show r e * d.sub g = σ by rw [hg]; exact mul_inv_cancel_left ..⟩

end OAI.NumberTheory.Langlands.WeilAtlas.Cut

namespace OAI.NumberTheory.Langlands.WeilAtlas.Pin

open GroupTheory.Langlands

open CFT Relative

variable {S : Site} {P : Formation S}
  {K F G : S.Obj} {T : Atlas P K} {a : Arrow K F} {a' : Arrow K G}
  {D D' : Type} [Group D] [TopologicalSpace D] [Group D'] [TopologicalSpace D']
  (p : Pin T a D) (p' : Pin T a' D')

/-- Strict inclusion over an arrow of fields. -/
structure Strict (g : Arrow F G) (j : D' →* D) : Prop where
  arrow : g.comp a = a'
  incl (x) : p.incl (j x) = p'.incl x

theorem strict_res (g : Arrow F G) :
    p.Strict (p.res g) g (p.over g).subtype :=
  ⟨rfl, fun x => (p.incl_res g x).symm⟩

variable {p p'}

variable {j : D' →* D} {n : ℕ} {b : GArrow F (T.L n)} {b' : GArrow G (T.L n)}

section

variable {g : Arrow F G} (h : p.Strict p' g j)
include h

theorem Strict.inj : Function.Injective j := by
  intro x y e
  apply p'.emb.injective
  rw [← h.incl, ← h.incl, e]

theorem Strict.gal (x) : p.gal (j x) = g.galMap (p'.gal x) := by
  apply a.injective_galMap a.fin
  rw [← a.gal_comp, h.arrow, ← p.comm, ← p'.comm, h.incl]

theorem Strict.mem (x) : x ∈ j.range ↔ p.gal x ∈ g.range := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [h.gal]; exact ⟨_, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := p'.lift (p.incl x) ⟨y, by
      change a'.galMap _ = _
      rw [p.comm, ← h.arrow, a.gal_comp, show g.galMap y = _ from hy]⟩
    exact ⟨z, p.emb.injective ((h.incl z).trans hz)⟩

theorem Strict.cut (d : Cut (T.f n) a b) (d' : Cut (T.f n) a' b') : Cut b g b' :=
  ⟨a.cancel (by rw [Arrow.assoc, h.arrow, d'.eq, d.eq])⟩

theorem Strict.proj (c : Cut b g b') (x) :
    p.proj b (j x) = c.sub (p'.proj b' x) := by
  change b.q (p.gal _) = c.sub (b'.q (p'.gal _))
  rw [h.gal, c.sub_q]

theorem Strict.pull (d : Cut (T.f n) a b) (d' : Cut (T.f n) a' b') :
    (p.chart d).Pulls (p'.chart d') j := by
  let c := h.cut d d'
  have ker (x) : p.proj b (j x) = 1 ↔ p'.proj b' x = 1 := by
    rw [h.proj c, map_eq_one_iff _ c.inj]
  refine ⟨ker, fun x hx => (h.mem x).mpr (c.le ((b.one_iff _).mp hx)), fun x hx => ?_⟩
  rw [(p'.pulls d').psi _ hx, (p.pulls d).psi _ ((ker _).mpr hx)]
  exact congrArg (T.rel n).ψ (h.incl x).symm

theorem Strict.ver_cl (x) :
    ver j p'.cl.toMonoidHom x = P.map g.base (p.cl x) := by
  obtain ⟨n, ⟨b, d⟩, b', d'⟩ := ((T.eventually_cut a).and (T.eventually_cut a')).exists
  have hp := h.pull d d'
  apply (P.emb b'.good).injective
  rw [← MonoidHom.comp_apply (P.map b'.base) (P.map g.base), ← P.comp, (h.cut d d').base,
    p.map_cl d, map_ver,
    show (P.map b'.base).comp _ = _ from MonoidHom.ext (p'.map_cl d')]
  exact ((p.chart d).trace_ver_trace _ _ (.id _) h.inj hp.map_ker hp.psi x).symm

theorem Strict.cl_norm (x) : p.cl (j x) = P.norm g.base (p'.cl x) := by
  obtain ⟨n, ⟨b, d⟩, b', d'⟩ := ((T.eventually_cut a).and (T.eventually_cut a')).exists
  let c := h.cut d d'
  obtain ⟨r, bij, hr⟩ := c.reps
  have : Finite (Exts g.base b.base) := Finite.of_injective _ (show Function.Injective r from
    fun x y e => Subtype.ext (by rw [← hr, ← hr, e]))
  let := Fintype.ofFinite (Exts g.base b.base)
  apply (P.emb b.good).injective
  rw [p.map_cl d, (p.chart d).trace_norm_prod (p'.chart d') c.sub j (.id _) (h.proj c)
      (fun x hx => ((h.pull d d').psi x hx).symm) r bij,
      P.norm_product g.good b.good b.gal ⟨_, c.base⟩]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [MonoidHom.id_apply, ← p'.map_cl d', P.act, ← MonoidHom.comp_apply, ← P.comp, hr]

end

section

variable {g : GArrow F G} (h : p.Strict p' g.toArrow j)

include h

theorem Strict.ker : (p.proj g).ker = j.range := by
  ext x
  rw [h.mem, ← g.one_iff]
  rfl

/-- The relative class is the arithmetic fundamental class. -/
theorem Strict.relative :
    ∃ R : Relative (p.proj g) (P.ρ g), R.cls = P.u g ∧
      (∀ x, R.ψ (j x) = p'.cl x) ∧
      (∀ x, R.trace x = P.map g.base (p.cl x)) := by
  obtain ⟨n, ⟨b, d⟩, b', d'⟩ := ((T.eventually_cut a).and (T.eventually_cut a')).exists
  let c := h.cut d d'
  obtain ⟨R, r, hc, ht⟩ := (p.chart d).exists_refines (P.inflation c)
    (p' := p.proj g) (fun _ => (c.down_q _).symm)
    (by rw [p.chart_cls]; exact P.fundamental b) _
    (by rw [p.chart_cls]; exact P.compat c)
  have e := (P.emb b'.good).injective
  refine ⟨R, hc, ?_, fun x => e (by
    rw [ht, ← MonoidHom.comp_apply, ← P.comp, c.base, p.map_cl d])⟩
  let j' := j.codRestrict (c.down.ker.comap (p.proj b))
    (fun x => by
      change c.down (p.proj b _) = 1
      rw [h.proj c]; exact (c.kerMap _).prop)
  intro x
  apply e
  rw [p'.map_cl d']
  refine (r.trace (j' x)).trans ?_
  refine ((p.chart d).res c.down.ker).trace_iso (p'.chart d') c.kerMap j' (.id _)
    c.kerMap_bij (fun x => Subtype.ext (h.proj c x)) ?_ x
  intro y hy
  rw [res_psi]
  exact ((h.pull d d').psi y hy).symm

end

section Turn

variable (p) (ā : Arrow K F) (w : T.W)
  (sq : ā.toClosureHom.comp (.auto (T.gal w)) = a.toClosureHom)

include sq

/-- The conjugate position. -/
theorem exists_turn : ∃ q : Pin T ā D,
    ∀ x, q.incl x = w * p.incl x / w := by
  let t : T.W →ₜ* T.W :=
    ⟨(MulAut.conj w).toMonoidHom, (continuous_const.mul continuous_id').mul continuous_const⟩
  have h (x) : a.galMap x = (T.gal w)⁻¹ * ā.galMap x * T.gal w := by
    rw [← sq, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply]
  refine ⟨⟨p.gal, t.comp p.incl, ?_, ?_, ?_⟩, fun _ => by rw [div_eq_mul_inv]; rfl⟩
  · exact ((Homeomorph.mulLeft w).trans (Homeomorph.mulRight w⁻¹)).isClosedEmbedding.comp p.emb
  · intro x
    change T.gal (w * p.incl x * w⁻¹) = _
    rw [map_mul, map_mul, map_inv, p.comm, h, ← mul_assoc, mul_inv_cancel_left,
      mul_inv_cancel_right]
  · rintro u ⟨x, hx⟩
    change ā.galMap x = T.gal u at hx
    obtain ⟨y, hy⟩ := p.lift (w⁻¹ * u * w) ⟨x, (h x).trans (by rw [hx, map_mul, map_mul, map_inv])⟩
    exact ⟨y, show w * p.incl y * w⁻¹ = _ by
      rw [hy, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]⟩

theorem turn_cl (q : Pin T ā D) (h : ∀ x, q.incl x = w * p.incl x / w) :
    q.cl = p.cl := by
  obtain ⟨n, ⟨b, d⟩, b', d'⟩ := ((T.eventually_cut a).and (T.eventually_cut ā)).exists
  let f := T.f n
  let σ := f.q (T.gal w)
  have e : σ.toRingHom.comp b.base = b'.base := by
    ext x
    apply (f.emb f.fin).injective
    change (f.emb _) ((f.res _ _ _) (b.base x)) = _
    rw [f.emb_res, a.emb_of_comp a.fin f.toClosureHom f.fin b.toClosureHom
      (congrArg Arrow.toClosureHom d.eq),
      ā.emb_of_comp ā.fin f.toClosureHom f.fin b'.toClosureHom
        (congrArg Arrow.toClosureHom d'.eq)]
    apply ā.bar.injective
    rw [ā.bar_emb, ← ClosureHom.auto_bar_apply (T.gal w), ← RingHom.comp_apply,
      ← ClosureHom.comp_bar, sq, a.bar_emb]
  have ker (x) : q.proj b' x = 1 ↔ p.proj b x = 1 := by
    rw [← (q.pulls d').ker, ← (p.pulls d).ker]
    let π := f.q.comp T.gal.toMonoidHom
    change π (q.incl _) = 1 ↔ π (p.incl _) = 1
    rw [h, map_div, map_mul, div_eq_one, mul_eq_left]
  ext x
  apply (P.emb b'.good).injective
  rw [q.map_cl d', ← congrArg P.map e, P.comp, MonoidHom.comp_apply, p.map_cl d]
  conv => rhs; unfold Relative.trace
  rw [map_ver]
  refine (q.chart d').trace_ver _ _ Subtype.val_injective ?_ ?_ x
  · rw [Subgroup.range_subtype]
    exact Subgroup.ext (fun x => (ker x).symm)
  · intro y
    change P.map σ.toRingHom ((p.chart d).ψ y.val) = (q.chart d').ψ y.val
    rw [(p.pulls d).psi _ y.prop, (q.pulls d').psi _ ((ker _).mpr y.prop), ← P.act f]
    change P.ρ f _ ((T.rel n).ψ (p.incl _)) = (T.rel n).ψ (q.incl _)
    rw [h]
    exact ((T.rel n).conj w (((p.pulls d).ker _).mpr y.prop)).symm

end Turn

variable (p p')

/-- Functoriality over an inclusion of fields up to conjugating the
positions. -/
theorem compat (g : Arrow F G) (j : D' →* D) (w : T.W)
    (sq : (g.comp a).toClosureHom.comp (.auto (T.gal w)) = a'.toClosureHom)
    (hj : ∀ x, p.incl (j x) = w * p'.incl x / w) :
    (∀ x, p.cl (j x) = P.norm g.base (p'.cl x)) ∧
    (∀ x, ver j p'.cl.toMonoidHom x = P.map g.base (p.cl x)) := by
  obtain ⟨q, hq⟩ := p'.exists_turn _ _ sq
  have h : p.Strict q g j := ⟨rfl, fun x => (hj x).trans (hq x).symm⟩
  rw [← p'.turn_cl _ _ sq q hq]
  exact ⟨h.cl_norm, h.ver_cl⟩

end OAI.NumberTheory.Langlands.WeilAtlas.Pin
