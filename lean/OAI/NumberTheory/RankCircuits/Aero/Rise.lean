module

public import OAI.NumberTheory.RankCircuits.Aero.Rent
public import OAI.NumberTheory.RankCircuits.Aero.Trim

/-! # Thermal limits of rent increments -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)

section
variable {X : Type}

def pads (A : Book X) := A.pairs.image Pair.site
@[simp] lemma pads_sites (A : Book X) : (pads A : Set X) = A.sites := by simp [pads,Book.sites]

lemma sites_subset {A B : Book X} (h : A.Fits B) : A.sites ⊆ B.sites := by
  rintro x ⟨p,hp,rfl⟩
  obtain ⟨q,hq,hf⟩ := h p hp
  exact ⟨q,hq,hf.1.symm⟩

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def glow (A : Book X) (p : Pair X) (k : X) :=
  max 0 (p.profile k - A.profile k)

lemma glow_eq (A : Book X) (p : Pair X) :
    glow A p = gain A.row (A.pairs ∪ {p}) - gain A.row A.pairs := by
  funext k
  rw [Pi.sub_apply,gain_eq,gain_eq]
  simp [glow,Book.profile,row_mem]

  rw [Finset.sup'_insert A.pairs_nonempty]
  grind

lemma glow_bounded {A : Book X} {p : Pair X} (h : p.site ∈ A.sites) :
    ∃ M, ∀ k, |glow A p k| ≤ M := by
  obtain ⟨q,hq,e⟩ := h
  refine ⟨max 0 (p.score-q.score), fun k => ?_⟩
  rw [glow,abs_of_nonneg (le_max_left ..)]
  have : q.profile k ≤ A.profile k := Finset.le_sup' (fun p => p.profile k) hq
  rw [Pair.profile,e] at this
  rw [Pair.profile]
  exact max_le_max le_rfl (by linarith)

lemma glow_sub {A B : Book X} (hf : A.Fits B) (p : Pair X) (k : X) :
    glow A p k - glow B p k = max 0 (min (B.profile k) (p.profile k) - A.profile k) := by
  have : A.profile k ≤ B.profile k := by
    refine Finset.sup'_le _ _ fun a ha => ?_
    obtain ⟨b,hb,h⟩ := hf a ha
    refine le_trans ?_ (Finset.le_sup' (fun p => p.profile k) hb)
    dsimp only [Pair.profile]
    rw [h.1]
    exact add_le_add h.2 le_rfl
  unfold glow
  grind

end

variable (r : d.Rep S) (F : Frame S)

/-- Width increment when adding a tap. -/
def rim (A : Book F.M) (p : Pair F.M) :=
  i.price.width ((insert p.site (pads A)).image F.site) - i.price.width ((pads A).image F.site)

def up (A : Book F.M) (p : Pair F.M) (T : ℝ) :=
  thermal (d.price i) F.site T A.row (A.pairs ∪ {p}) -
    thermal (d.price i) F.site T A.row A.pairs

lemma rise_map (A : Book F.M) (p : Pair F.M) :
    d.rise i (A.map F.site) (p.map F.site) = d.up i F A p i.t := by
  simp [rise,rentUp,rent,up,thermal,pairs_map,Finset.image_image]
  rfl

variable {A : Book F.M} {p : Pair F.M}

lemma rise_echo (hl : p.score < A.row.score) :
    (d.air r F.apt).Echo (fun i => d.up i F A p) (fun i => d.rim i F A p) (glow A p) := by
  have h := ((d.air r F.apt).echo (doubling _ _) (cozy_more hl)).sub
    ((d.air r F.apt).echo (doubling _ _) (cozy A))
  have e : sites A.row A.pairs = pads A := by simp [sites,pads,row_mem]
  have e' : sites A.row (A.pairs ∪ {p}) = insert p.site (pads A) := by
    ext; simp [sites,pads,row_mem]
  rw [e',e] at h
  rw [glow_eq]
  exact h

lemma rim_eq_zero (h : p.site ∈ A.sites) : d.rim i F A p = 0 := by
  rw [← pads_sites] at h
  rw [rim, Finset.insert_eq_of_mem h, sub_self]


lemma rise_limit (h : TapGood F A p) :
    Tendsto (fun i => d.rise i (A.map F.site) (p.map F.site)) r.f (𝓝 (tapBill F A p)) := by
  simp_rw [rise_map]
  exact ((d.rise_echo r F h.low).hot (glow_bounded h.site)
    (.of_forall fun i => d.rim_eq_zero i F h.site) (high r)).2

lemma rim_split {s : Split F.M} (h : SplitGood F A s) :
    ∀ᶠ i in r.f, d.rim i F A s.lo = d.rim i F s.B s.lo := by
  rcases h.sites with h₁ | h₂ | ⟨a,b,c,hab,hbc,hA,hB,hp⟩
  · exact .of_forall fun i => by
      rw [d.rim_eq_zero i F h₁,d.rim_eq_zero i F (sites_subset h.fits h₁)]
  · have e : pads s.B = pads A := Finset.coe_injective (by simpa)
    exact .of_forall fun i => by rw [rim,rim,e]
  have e : pads A = {Scene.xy b 0} := Finset.coe_injective (by simpa)
  have e' : pads s.B = {Scene.xy b 0,Scene.xy a 0} := Finset.coe_injective (by simpa)
  filter_upwards [exact_core r b b, exact_core r c b, exact_core r b c, exact_core r c a, exact_core r b a]
    with i h₀ h₁ h₂ h₃ h₄
  rw [rim,rim,e,e',hp]
  simp only [Finset.image_insert,Finset.image_singleton,Frame.site,Scene.Apt.site_xy_zero]

  have hi := i.price.width_insert {S.core b,S.core a} (Finset.mem_insert_self ..) (S.core c)
  have lo := i.price.width_mono (by simp : {S.core c,S.core a} ⊆ ({S.core c,S.core b,S.core a} : Finset _))
  simp [QPrice.dist,Real.dist_eq,abs_of_pos (sub_pos.mpr hab),
    abs_of_pos (sub_pos.mpr hbc),abs_of_neg (sub_neg.mpr hbc),
    abs_of_pos (sub_pos.mpr (hab.trans hbc))] at hi h₀ h₁ h₂ h₃ h₄
  linarith

lemma rise_split_limit {s : Split F.M} (h : SplitGood F A s) :
    Tendsto (fun i =>
      d.rise i (A.map F.site) (s.lo.map F.site) -
      d.rise i (s.B.map F.site) (s.lo.map F.site)) r.f (𝓝 (splitBill F A s)) := by
  have H := (d.rise_echo r F h.low).sub (d.rise_echo r F s.strict)
  rw [show glow A s.lo - glow s.B s.lo = _ from funext (glow_sub h.fits s.lo)] at H
  simp_rw [rise_map]
  refine (H.hot ?_ ?_ (high r)).2
  · obtain ⟨C,hC⟩ := h.bounded
    exact ⟨max 0 C, fun k => by rw [abs_of_nonneg (le_max_left ..)]; exact max_le_max le_rfl (hC k)⟩
  · exact (d.rim_split r F h).mono (fun i hi => sub_eq_zero.mpr hi)
