module
-- OAI.NumberTheory.EllipticRank changes: tiny row support via symmetric rank fractions.
public import OAI.NumberTheory.RankCircuits.Glaze.Action
public import OAI.NumberTheory.RankCircuits.Glaze.Lantern
public import OAI.NumberTheory.EllipticRank.Oscillator.Partition
public import OAI.NumberTheory.EllipticRank.Oscillator.Shutter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
set_option synthInstance.maxSize 4096
namespace Scope
variable {z : Station} (p : z.Scope)

variable {o : Obs z.G} {A : z.realGrid} {p}

open HFinset

lemma tender_scoped (p : z.Scope) {M} (h : z.Scoped 0 M) : p.Tender ⊤ M :=
  ⟨_,le_rfl,by trop,h⟩

lemma tender_shutter (p : z.Scope) (s) : p.Tender ⊤ (z.shutter s) :=
  p.tender_scoped (z.shutter_scoped _)

lemma shutter_rank (p : z.Scope) (s) :
    (p.project (z.shutter s)).rank = z.G.res (share s) * z.G.res p.w := by
  have := z.coords_nonempty
  rw [← z.dim_V p.width]
  refine Hom.rank_uniform (fun s => p.project (z.shutter s)) (by legal)
    (by rw [z.shutter_univ,p.project_one]) ?_ ?_ ?_ ?_ s
  · intro t
    rw [← p.project_mul (p.tender_shutter _) (p.tender_shutter _),z.shutter_idem]
  · intro s t h
    rw [← p.project_mul (p.tender_shutter _) (p.tender_shutter _),
      (z.shutter_disjoint _ _ h).1,p.project_zero]
  · intro s t h; rw [(z.shutter_disjoint _ _ h).2]
    ext x; rw [Hom.add_apply]; exact p.readsTop.add x (p.tender_shutter _) (p.tender_shutter _)
  · intro s t e
    obtain ⟨F,G,f,g,h⟩ := z.shutter_exchange _ _ e
    refine ⟨p.project F,p.project G,?_⟩
    rw [h,p.project_mul (p.tender_scoped f) ((p.tender_shutter t).mul (p.tender_scoped g)),
      p.project_mul (p.tender_shutter _) (p.tender_scoped g)]

theorem Reads.low (r : p.Reads o) (a : p.Tender o A)
    (s : HFinset z.coords) (hs : ∀ i j, i ∉ s → A i j = 0)
    (tiny : ((HFinset.card s : ℝˢ)) ≺ₐ[o.q.v] (hcard z.coords : ℝˢ))
    (x : (z.V p.w).El o) : p.project A x = 0 := by
  have e : (p.project (z.shutter s)).range ⊆[o] ⊥ := by
    rw [HX.Obj.Sub.leAt_iff_vanish,HX.Obj.Sub.leak_bot,← Hom.rank,p.shutter_rank]
    have : o.q.Tiny (share s) := by unfold share; trop
    rtrop
  have h := HX.Obj.Sub.mem_bot.mp <| e ((p.project (z.shutter s)).apply_mem_range (p.project A x))
  rwa [← r.mul x (p.tender_shutter s).coarsen a,z.shutter_fix s A hs] at h

/-- Lantern with internal key index. -/
@[internal] def Glow (u δ ε : ℝˢ) {I : NSA.Obj.{0}}
    (k : z.coords ⟶ᵢ I) (A : z.realGrid) :=
  ★(Lantern u δ ε (fun i j => k i = k j) A)
theorem Reads.align (r : p.Reads o)
    {u δ ε : ℝˢ} (un : 0 ≤ u) (ut : u ≺ₐ[o.q.v] p.pay)
    (dt : o.q.Tiny δ) (et : ε ≤ -(2 * p.pay))
    {I : NSA.Obj.{0}} {k : z.coords ⟶ᵢ I} (lamp : Glow u δ ε k A) :
    p.Tender o A ∧ ∃ B, p.Focused B ∧ (∀ i j, k i ≠ k j → B i j = 0) ∧
      ∀ x : (z.V p.w).El o, p.project A x = p.project B x := by
  obtain ⟨a,B,U,V,s,b,y,v,e,f,t,g⟩ :
      z.Scoped u A ∧ ∃ (B U V : z.realGrid) (s : HFinset z.coords),
      z.Scoped u B ∧ z.Scoped u U ∧ z.Scoped u V ∧
      (∀ i j, k i ≠ k j → B i j = 0) ∧
      (∀ i j, i ∉ s → V i j = 0) ∧
      (HFinset.card s : ℝˢ) ≤ δ * hcard z.coords ∧
      p.snap (A - (B + U*V)) = 0 := by
    have zt : hlog p.radix + ε < -2 := by
      linarith [p.log_bounds.2.2, show 3 < p.pay by trop]
    have rp := p.log_bounds.1
    zstd z with lamp zt rp
    obtain ⟨a,B,U,V,s,b,y,v,e,f,t,g⟩ := lamp
    refine ⟨a,B,U,V,s,b,y,v,e,f,t, trim_zero fun i j => ?_⟩
    have l := (Real.exp_lt_exp.mpr zt)
    rw [Real.exp_add,Real.exp_log (by linarith),Real.exp_neg] at l
    have n := g i j
    rw [tsum_fintype] at n
    rw [←sub_sub]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left n (by positivity)) (l.trans_le (by
      rw [inv_eq_one_div]
      gcongr
      norm_num
      linarith [Real.add_one_le_exp 2]))
  have a' : p.Tender o A := ⟨_,un,ut,a⟩
  have b' : p.Tender o B := ⟨_,un,ut,b⟩
  have u' : p.Tender o U := ⟨_,un,ut,y⟩
  have v' : p.Tender o V := ⟨_,un,ut,v⟩
  have nn : 0 ≤ (HFinset.card s : ℝˢ) := by standardize; positivity
  have pc : 0 < (hcard z.coords : ℝˢ) := by
    have ne := z.coords_nonempty
    zstd z with ne
    exact Nat.cast_pos.mpr Nat.card_pos
  refine ⟨a',B,b'.focused,e,fun x => ?_⟩
  have uv := u'.mul v'
  have w := b'.add uv
  have d := a'.sub w
  have null : p.project (A - (B + U*V)) x = 0 :=
    r.project_eq d (by simp [g,strut_zero,raise])
  have q := r.add x d w
  rwa [show A - (B + U*V) + (B + U*V) = A by standardize; simp, null, zero_add, r.add x b' uv,
    r.mul x u' v', r.low v' s f (by trop), Hom.apply_zero, add_zero] at q

end Scope
end OAI.NumberTheory.RankCircuits.Square.Station
