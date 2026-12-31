module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale.Range
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Flurry

/-! # Fashion report: a window for any flavorful price -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open FieldSetup Wall Insertion
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}
  {x : h.Blaze}

open Filter _root_.Topology Garland Rates

lemma NearPair.sync_win {i} {a : h.q.Pair} {z : h.pose i}
    (n : NearPair a z) (w : l.Window) (s) :
    Tags.String.Synch 1 ((a.window w).string s) (((h.pair z).window w).string s) :=
  ⟨fun j => ((n.sync s).lat j).smul (.refl ..), (n.sync s).aux⟩

namespace Panes
open MulOpposite

private def lat (m : Panes h) (j : Fin m.n) : S.Lat0 p :=
  ((m.y j).radio l.field ()).lat (Fin.last _)

private lemma window (m : Panes h) {t a} (hit : m.Hit t a)
    {i} {z : h.pose i} (n : NearPair a z)
    {d} (d₁ : d ≤ m.τ * t) (d₂ : d ≤ 1) :
    ∃ w : l.Window, w.1 = 1 ∧ ∃ j,
      (fun _ => ((h.pair z).window w).label) ∈ m.U j ∧
      Coset.Close (Fr.ideal p d) (lat m j) ((h.pair z).window w).lat0 := by
  obtain ⟨j,g,label,near⟩ := hit
  let w : l.Window := (1,g (),1)
  refine ⟨w,rfl,j,?_,?_⟩

  · let := l.action
    change (fun _ => l.geometry.view (h.pair z).label w) ∈ _
    have blur d : l.geometry.blur d 1 = d := by
      change (1 : MGL _ (Adele F))⁻¹ • d = _
      simp
    have shift d : l.geometry.shift d 1 = d := by
      change (Offset.adel (1 : Offset S.n F))⁻¹ • d = _
      simp
    simp only [w,Plaque.Geo.view,blur,shift,← n.label]
    exact label
  · rw [← Scope.Quake.Pair.lat0_symm _ (h.g.base ())]
    refine Coset.Close.trans ?_ (((n.sync_win w _).mono d₂).lat _)
    let e : (h.g.shape h.g.base).Depths := .const d
    have le : e ≤ (m.τ * t) • (m.basin j).w := by
      intro i k
      change d ≤ (m.τ * t) * 1
      simpa using d₁
    exact (near.symm.mono le).lat () _

end Panes

def fashion (x : h.Blaze) {i} (z : h.pose i) (w : l.Window) : x.G.Plates l :=
  fun b => (((h.pair z).window w).site (x.G.side b)).plate

namespace Sale

def Trend (r : Sale x) (F₀ : S.Metar) (s c : ℝ) (i : u.I) : Prop :=
  ∀ (z : h.pose i) y, r.yummy c ⟨i,z⟩ y →
    ∃ w : l.Window, w.1 = 1 ∧ Mild (fashion x z w) F₀ s (r.θ*c) ∧
      r.Gift c y (fashion x z w)


lemma Pre.trends {r : Sale x} (hr : r.Pre) :
    ∃ F₀, ∀ᶠ s in atTop, ∀ᶠ c in 𝓝[>] (0:ℝ),
      ∀ᶠ i in u.U.f, r.Trend F₀ s c i := by
  obtain ⟨L,hL,H,hH⟩ := hr.clear.roof
  obtain ⟨n,t,pos,fc⟩ := Flurry.forecast l (h.y h.j) (Set.finite_range (Panes.lat r.m))
  let F₀ : S.Metar := ⟨L,hL,n⟩
  obtain ⟨d,pd,tag⟩ := TagSynch.residual h.q.tag
  have venue : ∀ᶠ i in u.U.f, TagSynch d (h.venue i).tag h.q.tag :=
    eventually_all.mpr fun _ => h.valid.v _ h.mem _ _
  refine ⟨F₀,?_⟩
  have high : Tendsto (fun s => pot s 0.030) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num))
  have cap' : Tendsto cap atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num))
  filter_upwards [high.eventually (eventually_ge_atTop H),
    cap'.eventually (eventually_ge_atTop (1/r.m.τ))] with s height thin
  have shy (f : ℝ → ℝ) (hf : Continuous f) (z : f 0 = 0) {b} (hb : 0 < b) :
      ∀ᶠ c in 𝓝[>] (0:ℝ), f c ≤ b :=
    mem_nhdsWithin_of_mem_nhds (hf.continuousAt.eventually (ge_mem_nhds (z.trans_lt hb)))

  filter_upwards [self_mem_nhdsWithin,
    shy (fun c => pot s 0.020 * (r.θ*c)) (by fun_prop) (by simp) pd,
    shy (fun c => (r.θ*c) / cap s) (by fun_prop) (by simp) (lt_min pos one_pos),
    shy (fun c => r.θ * (r.K₀*r.E*c)) (by fun_prop) (by simp) (lt_min pd one_pos)]
    with c pc shallow clear deep
  rw [le_min_iff] at clear
  have floor : (r.θ*c) / cap s ≤ r.m.τ * (r.θ*c) := by
    rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos hr.rate pc).le
    rw [← one_div,div_le_iff₀' (by positivity)]
    exact (div_le_iff₀ hr.clear.pos).mp thin
  filter_upwards [venue] with i tagged z y hy
  obtain ⟨a,nr,hit,pay⟩ := hy
  obtain ⟨w,off,j,label,frost⟩ := r.m.window hit nr floor clear.2
  refine ⟨w,off,?_,?_⟩
  · intro b
    exact fc.weather (q := h.venue i) (F₀ := F₀)
      ((tagged.trans tag).mono shallow)
      (S.roof_mono Set.Subset.rfl height (hH j _ label))
      clear.1 (Set.mem_range_self j) frost _

  · intro b q pos reach low
    obtain ⟨price,hp,cost,target⟩ := pay (fun _ => w.2.1⁻¹) b q pos reach low
    refine ⟨price,hp,cost, ?_⟩
    intro t ht le k
    obtain ⟨le₁,le₂⟩ := le_min_iff.mp (le.trans deep)
    apply target (x.G.side k) _ t ht
    · intro j
      exact (tag.mono le₁) _
    · have near := ((nr.sync_win w (x.G.side k)).mono le₂).symm
      have p : (h.venue i).Presents (fashion x z w k)
          (((h.pair z).window w).string (x.G.side k)) := (h.venue i).presents_plate ..
      constructor
      · intro j
        rw [p.vertex]
        exact near.lat j
      · intro j
        rw [p.aux]
        exact near.aux j

end Sale
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
