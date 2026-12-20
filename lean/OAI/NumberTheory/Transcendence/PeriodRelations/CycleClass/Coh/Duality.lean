module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Trace

/-!
# Duality including product normalization
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

namespace Tracing

variable [IsAlgClosed k] [Transverse] [ChernIdentities.{u}] (r : H.Tracing c t)
include r

lemma top_mul (p : PC X d) {z : H.Total X} (dz : Deg (2*d) z) (nz : t X z ≠ 0)
    {x} (dx : Deg (2*d) x) :
    x = (t X x / t X z) • z := by
  exact r.top_eq p (r.dimensionTrace p.sp p.dim) dx (dz.smul _)
    (by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ nz])

lemma prod_of_test {e} (p : PC X d) (q : PC Y e)
    {u : H.Total X} (du : Deg (2*d) u) (nu : t X u ≠ 0)
    {v : H.Total Y} (dv : Deg (2*e) v) (nv : t Y v ≠ 0)
    (eqn : t _ (H.pullTotal (fst X Y) u * H.pullTotal (snd X Y) v) = t X u * t Y v)
    (x : H.Total X) (y : H.Total Y) :
    t _ (H.pullTotal (fst X Y) x * H.pullTotal (snd X Y) y) = t X x * t Y y := by
  induction x using Total.induction with
  | zero => simp
  | add _ _ ih jh => simp only [map_add, add_mul, ih, jh]
  | incl i x =>
    induction y using Total.induction with
    | zero => simp
    | add _ _ ih jh => simp only [map_add, mul_add, ih, jh]
    | incl j y =>
      rcases lt_or_ge (2*(d:ℤ)) i with h | hi
      · rw [r.high_zero_tr p.sp p.dim h (deg_incl x)]; simp
      rcases lt_or_ge (2*(e:ℤ)) j with h | hj
      · rw [r.high_zero_tr q.sp q.dim h (deg_incl y)]; simp
      by_cases h : i+j = 2*(d+e : ℕ)
      · obtain rfl : i = 2*d := by omega
        obtain rfl : j = 2*e := by omega
        rw [r.top_mul p du nu (deg_incl x), r.top_mul q dv nv (deg_incl y)]
        simp only [map_smul, smul_mul_assoc, mul_smul_comm, eqn, smul_eq_mul]
        ring
      · rw [pullTotal_incl, pullTotal_incl, ← H.incl_cup _ rfl,
          r.trace_off (p.prod q).sp (p.prod q).dim h]
        by_cases k : i = 2*d
        · rw [r.trace_off q.sp q.dim (by omega), mul_zero]
        · rw [r.trace_off p.sp p.dim k, zero_mul]

end Tracing

open Scheme.IdealSheafData

lemma BundleFormula.pull_point [CycleIntersection] [ChernIdentities.{u}] (h : H.BundleFormula c SP)
    (hx : SP X) (hy : SP Y) (f : X ⟶ Y) [Flat f.hom]
    (s : Sect Y) (j : Z ⟶ X)
    (sq : IsPullback j.hom Z.π f.hom s.hom)
    (hd : Order.coheight (s.hom (basePt k)) = d) :
    H.pullTotal f (H.prime c Y (s.hom (basePt k))) =
      H.emb c j d := by
  have := sect_closed s
  rw [H.prime_eq_ch c _ _ hd, pullTotal_incl, h.splitting.power.pull_ch hx hy,
    K0.prime, hy.prime.pull_flat hx.prime.regular f.hom inferInstance,
    point_ker_sect, ← ker_of_closed_pullback sq]
  rfl

lemma degree_section (f : X ⟶ Y) (s : Y ⟶ X) (h : s ≫ f = 𝟙 _)
    (y : Y.X) : f.hom.residueDegree (s.hom y) = 1 := by
  have k := s.hom.residueDegree_comp f.hom y
  rw [← comp_hom, h, id_hom, Scheme.Hom.residueDegree_of_preimmersion (𝟙 Y.X)] at k
  exact (mul_eq_one.mp k.symm).1

namespace Tracing

variable [CharZero E] [CycleIntersection] [IsAlgClosed k] [Transverse] [Cutting] [ChernIdentities.{u}]
variable (r : H.Tracing c t)
include r

lemma prod_conn {e} (p : PC X d) (q : PC Y e) (x : H.Total X) (y : H.Total Y) :
    t _ (H.pullTotal (fst X Y) x * H.pullTotal (snd X Y) y) = t X x * t Y y := by
  obtain ⟨L,hL,-⟩ := r.ample p
  obtain ⟨n,hn,en⟩ := r.hyper_pow p hL
  obtain ⟨b,cb⟩ := q.closed
  have eb := r.trace_prime q.sp b cb
  refine r.prod_of_test p q (deg_c_pow c L d) ?n (deg_point c q.dim cb)
    (by rw [eb]; exact one_ne_zero) ?_ x y
  case n => rw [en]; exact_mod_cast hn.ne'
  obtain ⟨a,g⟩ := p.generic
  obtain ⟨s,rfl⟩ := exists_sect cb
  have := MorphismProperty.of_isPullback (prod_pb X Y) p.sp.1
  have := slice_closed X s
  rw [r.pull_point (p.prod q).sp q.sp _ s _ (slice_fiber X s) (closed_cod q.dim cb),
    emb_prime (p.prod q).dim p _ g,
    ((deg_c_pow c L d).pull (fst X Y)).comm (by simp), eb, mul_one]
  have ef : (fst X Y).hom ((slice X s).hom a) = a := by
    rw [← Scheme.Hom.comp_apply, ← comp_hom, slice, pair_fst, id_hom]
    rfl
  have ed : dimZ _ ((slice X s).hom a) = dimZ _ ((fst X Y).hom ((slice X s).hom a)) := by
    rw [ef]; unfold dimZ; rw [(X.prod Y).π.height_eq_of_isPreimmersion]
  have k := r.degree_proj (p.prod q).sp p.sp _ _ ed hL
  rw [ef, degree_section (fst X Y) (slice X s) (pair_fst ..),
    r.generic p.sp g, gen_dim p.dim g] at k
  simpa only [Nat.cast_one, one_mul] using k

lemma prod_left (p : PC X d) (hy : SP Y) (x : H.Total X) (y : H.Total Y) :
    t _ (H.pullTotal (fst X Y) x * H.pullTotal (snd X Y) y) = t X x * t Y y := by
  let q := hy.parts
  have sq := q.part.baseChange (snd X Y).hom _ _ (fun i => (isPullback_id_prodMap X (q.f i)).flip)
  rw [r.trace_partition (p.sp.prod hy) _ sq, r.trace_partition hy q.f q.part, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := p.sp.prod (q.good i)
  rw [r.pullTotal_mul h (p.sp.prod hy), r.pullTotal_pull h (p.sp.prod hy) p.sp,
    r.pullTotal_pull h (p.sp.prod hy) hy, prodMap_fst, prodMap_snd, Category.comp_id,
    ← r.pullTotal_pull h (q.good i) hy, r.prod_conn p (q.pc i)]

lemma prod_canonical (hx : SP X) (hy : SP Y) (x : H.Total X) (y : H.Total Y) :
    t _ (H.pullTotal (fst X Y) x * H.pullTotal (snd X Y) y) = t X x * t Y y := by
  let p := hx.parts
  have sq := p.part.baseChange (fst X Y).hom _ _ (fun i => (isPullback_prodMap_id (p.f i) Y).flip)
  rw [r.trace_partition (hx.prod hy) _ sq, r.trace_partition hx p.f p.part, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (p.good i).prod hy
  rw [r.pullTotal_mul h (hx.prod hy), r.pullTotal_pull h (hx.prod hy) hx,
    r.pullTotal_pull h (hx.prod hy) hy, prodMap_fst, prodMap_snd, Category.comp_id,
    ← r.pullTotal_pull h (p.good i) hx, r.prod_left (p.pc i) hy]

lemma traceDuality : H.TraceDuality c t where
  toTracing := r
  finite hx := (r.tracePerfect hx).finite
  perfect hx := (r.tracePerfect hx).perfect
  trace_prod {X Y Z} hx hy f g sq x y := by
    have hz := hx.of_prod hy f g sq
    have := pair_isIso f g sq
    have s : Partition (fun _ : Unit => (pair f g).hom) := by
      refine ⟨fun _ => inferInstance, fun z => ⟨(), ?_, fun _ _ => rfl⟩⟩
      exact (pair f g).hom.surjective z
    rw [← r.prod_canonical hx hy, r.trace_partition (hx.prod hy) _ s,
      Fintype.sum_unique, r.pullTotal_mul hz (hx.prod hy), r.pullTotal_pull hz (hx.prod hy) hx,
      r.pullTotal_pull hz (hx.prod hy) hy, pair_fst, pair_snd]

end Tracing

lemma Weak.traceDuality [CharZero E] [CycleIntersection] [IsAlgClosed k] [Transverse] [Cutting] [ChernIdentities.{u}]
    (w : H.Weak c) : ∃ t, H.TraceDuality c t := by
  obtain ⟨t,r⟩ := w.tracing
  exact ⟨t,r.traceDuality⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
