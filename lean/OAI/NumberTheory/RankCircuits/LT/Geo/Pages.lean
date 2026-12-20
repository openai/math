module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Bound
public import OAI.NumberTheory.RankCircuits.LT.Geo.Curtain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}
local notation "G" => GL2 (Ade K)

def shift (a : ℝ) (m : Step) (f : C_c(G, ℂ)) : C_c(G, ℂ) :=
  ⟨⟨fun x => f (boom K a m * x), by fun_prop⟩,
    f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft _)⟩

theorem shift_apply (a m) (f : C_c(G, ℂ)) (x) : shift a m f x = f (boom K a m * x) := rfl

theorem wall_thin {a} (ground : FloorAt K a) : Thin (wall K a) := fun _ => ground.discrete

namespace Side

variable (s : Side t K) (a : ℝ) (f : C_c(GL2 (Ade K), ℂ))

def page (l : Label t) (x : G) : ℂ :=
  ∑' r : {r // s.Flag l r}, f (s.sight a r.val x)

def contribution (l : Label t) : ℂ :=
  ∫ x, s.page a f l x ∂room K a

private theorem page_zero (l) (x)
    (hz : ∀ r, s.Flag l r → f (s.sight a r x) = 0) : s.page a f l x = 0 := by
  rw [page,tsum_congr (g := fun _ => 0) (fun r => hz _ r.2),tsum_zero]

theorem missing {q} (no : ¬∃ δ, s.Solves q δ) (m) :
    Integrable (s.page a f (q,m)) (room K a) ∧ s.contribution a f (q,m) = 0 := by
  have h : s.page a f (q,m) = fun _ => 0 :=
    funext fun _ => s.page_zero _ _ _ _ fun _ flag => (no (s.tagged_solves flag.1)).elim
  rw [contribution,h]
  exact ⟨integrable_zero ..,integral_zero ..⟩

variable {a}

private theorem stackPages (ground : FloorAt K a)
    (esc : ∀ x, f x ≠ 0 → Escapes (s.cast x)) (x) :
    HasSum (fun l => s.page a f l x) (kernel a f x (Ade.mapG s.σ x)) := by
  let px (r) := f (s.sight a r x)
  have sm : Summable px := by
    have h := (wall_thin ground).summable
      (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x⁻¹)) (Ade.mapG s.σ x)
    simpa [px,sight,whirl,mul_assoc,Ade.mapG] using h
  let i (p : Σ l : Label t, {r // s.Flag l r}) := p.2.val
  have inj : Function.Injective i := by
    rintro ⟨l,r,hr⟩ ⟨l',r',hr'⟩ (e : r = r')
    subst r'
    cases s.flag_unique hr hr'
    rfl
  have hz (r) (h : r ∉ range i) : px r = 0 := by
    by_contra hf
    obtain ⟨l,hl⟩ := s.flag_escapes (esc _ hf)
    exact h ⟨⟨l,r,hl⟩,rfl⟩
  exact ((inj.hasSum_iff hz).mpr sm.hasSum).sigma fun l => (sm.subtype _).hasSum

theorem collect (ground : FloorAt K a)
    (esc : ∀ x, f x ≠ 0 → Escapes (s.cast x))
    (int : ∀ l, Integrable (s.page a f l) (room K a)) :
    HasSum (s.contribution a f) (tr a (Ade.mapG s.σ) f) := by
  obtain ⟨I,hI⟩ : ∃ I : Finset (Label t), ∀ l ∉ I, ∀ x, s.page a f l x = 0 := by
    have h := s.labels ground f.hasCompactSupport
    refine ⟨h.toFinset,fun l hl x => s.page_zero _ _ l x fun r hr => ?_⟩
    by_contra hf
    exact hl (h.mem_toFinset.mpr ⟨r,hr,x,subset_tsupport _ hf⟩)
  have e (x) := (s.stackPages f ground esc x).unique
    (hasSum_sum_of_ne_finset_zero (fun l h => hI l h x))
  unfold contribution tr
  simp_rw [e]
  rw [integral_finsetSum I (fun l _ => int l)]
  exact hasSum_sum_of_ne_finset_zero fun l hl => by simp_rw [hI l hl]; exact integral_zero ..

private theorem pairings {q δ} (sol : s.Solves q δ) (m) :
    ∃ h : {r // s.Flag (q,m) r} → Latch K, (∀ r, s.wind (δ,m) (h r) = r.val) ∧
      Function.Bijective (fun p : _ × Mast q => s.sling q p.2 * h p.1) := by
  have hc (r : {r // s.Flag (q,m) r}) := (s.flag_fiber sol m r.val).mp r.2
  choose h he using hc
  have hw r z : s.wind (δ,m) (s.sling q z * h r) = r.val :=
    ((s.line_fiber sol m _ _).mpr ⟨z,rfl⟩).symm.trans (he r)
  refine ⟨h,he,?_,?_⟩
  · rintro ⟨r,z⟩ ⟨r',z'⟩ e
    change s.sling q z * h r = s.sling q z' * h r' at e
    have hh : r = r' := Subtype.ext (by rw [← hw r z,e,hw])
    subst r'
    exact Prod.ext rfl (s.sling_injective q (mul_right_cancel e))
  · intro x
    let r : {r // s.Flag (q,m) r} := ⟨_,(s.flag_fiber sol m _).mpr ⟨x,rfl⟩⟩
    obtain ⟨z,hz⟩ := (s.line_fiber sol m (h r) x).mp (he r)
    exact ⟨(r,z),hz⟩

theorem turn_page (ground : FloorAt K a)
    {q δ} (sol : s.Solves q δ) {m} (g : C_c(G, ℂ))
    (hg : ∀ x, HasSum (fun z => g (s.line a q z * x)) (shift a m f (s.orbit δ x))) :
    Integrable (s.page a f (q,m)) (room K a) ∧
      s.contribution a f (q,m) = ∫ x, g x ∂Measure.haar := by
  obtain ⟨h,he,bije⟩ := s.pairings sol m
  have e : s.page a f (q,m) = fun x => ∑' y, g (wall K a y * x) := by
    funext x
    have sm := ((wall_thin ground).summable g.hasCompactSupport x).hasSum
    have hm := (bije.injective.hasSum_iff (fun y hy => (hy (bije.surjective y)).elim)).mpr sm
    unfold page
    apply HasSum.tsum_eq
    refine hm.prod_fiberwise (fun r => ?_)
    rw [show r.val = s.wind (δ,m) (h r) from (he r).symm,← sight_wall,sight_boom,← shift_apply]
    simp only [Function.comp_apply,map_mul,mul_assoc]
    exact hg _
  rw [contribution,e]
  exact ground.unfolds g.continuous g.hasCompactSupport

theorem line_thin (ground : FloorAt K a) (q) : Thin (s.line a q) :=
  fun D h => show (s.sling q ⁻¹' (wall K a ⁻¹' D)).Finite from
    (ground.discrete h).preimage (s.sling_injective q).injOn

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
