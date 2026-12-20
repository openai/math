module

public import OAI.NumberTheory.ShaAV.MX.Assembly.API
public import OAI.NumberTheory.ShaAV.Disc.Defs
import OAI.NumberTheory.ShaAV.MX.Bridge.Spans
import OAI.NumberTheory.ShaAV.MX.Bridge.Frame
import OAI.NumberTheory.ShaAV.Analytic.Cauchy


noncomputable section
namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets OAI.NumberTheory.RankCircuits EC Filter

variable [NNData]

namespace Bridge

variable {q : Nat.Primes}

private structure Good (X : AV) (e : ℂ ≃+* Cp q) : Prop extends Nice X.param e where
  inc (l : ℕ) (j : X.ι) (d : Fin X.g →₀ ℕ) :
    MvPowerSeries.coeff d ((X.param.inc l).coord j) ∈ ball e

variable [NNTheory] [PathKit]

private lemma cofinite_good [DiscKit] (X : AV) [X.Algebraic] :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp q, Good X e := by
  obtain ⟨F, _, hF⟩ := AV.Algebraic.exists_defined (X := X)
  have hp := X.param_defined hF
  obtain ⟨C, hc⟩ := X.param.gauss_inc hF hp
  filter_upwards [cofinite_nice (hp.mono (le_alg F)), C.cofinite] with q hn h e
  refine ⟨hn e, fun l j d => ?_⟩
  have hb := hc l (.fin e) j
  simp only [h e, inv_one, one_pow] at hb
  change (World.fin e).v _ ≤ 1
  simpa using hb.coeff_uniform one_pos d

variable [MetricKit] {X : AV} [X.Algebraic] [X.Standard]
variable {A : DynData X} {l : ℕ}
variable {I : Type} [Finite I] {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}
variable {o : I} {z : I → X}

private lemma track [SmoothKit] (hg : Good X e) (hz : Span A e Y o z) :
    ∃ path : I → A.Path,
      ((∀ i, z i = z o) → ∀ i, path i = A.still) ∧
      On e (psRing A.K e Y) o (fun i => X.lift (z i) + (path i).val) := by
  let x (i) := z i - z o
  have hr (i) := A.rat _ (hz.site i)
  have hx (i) : X.Rat A.K (x i) := A.defined.rat_sub (hr i) (hr o)
  obtain ⟨t, ht, hadm, h, h0⟩ := hg.toNice.interpolate A.defined (X.param_defined A.defined)
    hz.nodes o x (sub_self _) hx hz.related
  refine ⟨fun i => ⟨t i - X.lift (x i), by simp [ht],
    (hadm i).sub (PV.Inf.adm_lift (hx i)) A.defined⟩, ?_, ?_⟩
  · intro hc i
    apply Subtype.ext
    have e0 (i) : x i = 0 := sub_eq_zero.mpr (hc i)
    change t i - _ = 0
    rw [e0, PV.Inf.lift_zero, h0 e0, sub_self]
  · have hid (i) : X.lift (z i) + (t i - X.lift (x i)) = t i + X.lift (z o) := by
      unfold x
      rw [PV.Inf.lift_sub]; abel
    simp only [hid]
    exact h.add hg.slack hz.nodes.plate A.defined
      (.const hg.slack hz.nodes.plate (hr o))

private lemma packet (hg : Good X e) (hz : Span A e Y o z)
    (path : I → A.Path)
    (hp : On e (psRing A.K e Y) o (fun i => X.lift (z i) + (path i).val))
    (g : X) (hr : X.Rat A.K g) :
    On e (packRing _ A.K e Y) o
      (fun i => pathPoint X l (X.lift (g + z i) + (path i).val)) := by
  simp only [PV.Inf.lift_add, add_assoc]
  unfold pathPoint
  refine On.add hg.slack hz.nodes.pack_plate A.defined ?_ ?_
  · exact (On.add hg.slack hz.nodes.plate A.defined
      (.const hg.slack hz.nodes.plate hr) hp).map (MvPowerSeries.rename Sum.inl)
        (fun _ => pack_inl)
  · refine ⟨fun _ => 1, by simp, fun j => ?_⟩
    simp only [one_mul, PV.Inf.rename_coord]
    have h := X.param.adm_inc A.defined (X.param_defined A.defined) l
    exact pack_inr (fun d => ⟨(h.coord j).mem d, hg.inc l j d⟩)

variable [ArchTorusKit] [SmoothKit]

private lemma bridge (W : Draw A l) (hg : Good X e) (hq : q ∈ A.need)
    (hz : Span A e Y o z) :
    ∃ path : I → A.Path,
      ((∀ i, z i = z o) → ∀ i, path i = A.still) ∧
      ∀ᶠ j in atTop, Raw.Records A.K e Y (fun i => (W.pack j).eval (z i) (path i)) := by
  obtain ⟨path, h0, h⟩ := track hg hz
  refine ⟨path, h0, ?_⟩
  filter_upwards [W.good] with j hj
  intro k rc c
  let g := A.point l rc.1
  let t (i) := pathPoint X l (X.lift (g + z i) + (path i).val)
  have ht : On e (packRing _ A.K e Y) o t :=
    packet hg hz path h g (A.rat _ (A.point_mem W.dvd _))
  have he : (2 ^ l : ℕ) • (t o).base = (2 ^ l : ℕ) • z o := by
    simp [t, (path o).property.1, g, smul_add, A.point_killed]
  have hcol := ht.column hg.slack hz.nodes.pack_plate A.defined A.pole
    (by rw [he]; exact A.avoid q hq e _ W.dvd _ (hz.site _))
    (W.R j) c (fun a => ⟨hj.rat .., hj.integral q hq e a c⟩)
  exact (mem_packRing.mp hcol rc.2.val) k

private lemma all_bridges (W : Draw A l)
    (hg : ∀ q ∈ A.need, ∀ e : ℂ ≃+* Cp q, Good X e) : Raw.SolBridge W.pack where
  ram := by
    intro M S i _ q hq w τ
    have g := hg q (.inr hq)
    have h := A.valid S
    obtain ⟨e, he, hz⟩ := ram_span A (fun e => (g e).slack)
      (h.mem i) (h.follows q hq w τ i)
    exact ⟨e, he, bridge W (g e) (.inr hq) hz⟩
  meet := by
    intro M S i _ w σ t hh
    obtain ⟨e, he, hc⟩ := hh
    have g := hg A.p A.p_mem e
    obtain ⟨path, _, h⟩ := bridge W g A.p_mem <|
      meet_span A g.slack ((A.valid S).mem i σ) (A.tor_mem _) (hc i)
    refine ⟨e, he, path false, path true, ?_⟩
    filter_upwards [h] with j hj
    refine (congrArg (Raw.Records _ _ _) ?_).mp hj
    funext b
    cases b <;> rfl

end Bridge

public theorem bridgeKit [NNTheory] [PathKit] [MetricKit] [ArchTorusKit] [SmoothKit] [DiscKit] :
    BridgeKit where
  bridge X _ _ _ _ _ _ := by
    filter_upwards [eventually_need X (Bridge.cofinite_good X)] with A hg
    exact fun _ _ W _ => Bridge.all_bridges W hg

end SAV.MX
