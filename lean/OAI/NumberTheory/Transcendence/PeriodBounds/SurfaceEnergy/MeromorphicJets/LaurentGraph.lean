module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ColumnBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.AcyclicTwist

/-!
# Pages: Scalar Laurent graph
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line

variable [IsSurface S] {p : Port S} {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}
variable {t : Scope S} {f g h : S → ℂ} {L : Line S}

lemma port_regular (hp : p.sound) {e : S → ℂ} (he : L.Frame e p.center) :
    L.Regular f p.center ↔ AnalyticAt ℂ (fun z => f (place p z) / e (place p z)) 0 := by
  rw [← place_zero p] at he ⊢
  exact he.read _ (zeroDeck hp)

section
variable [Fintype ι] {n : ℕ} {a : ι × Fin n → ℂ}

def Seed.mix (s : Seed S ι) (P : ι → Port S) (a : ι × Fin n → ℂ) : S → ℂ :=
  ∑ j : ι × Fin n, a j • s.sectionFn P j.1 j.2

namespace Sound

variable [CompactSpace S] (H : Sound s P)
include H

lemma coeffs (a : ι × Fin n → ℂ) (i : ι) (hz : ‖z‖ ≤ 1) :
    HasSum (fun m => s.response P a i m * z^m)
      (s.mix P a (place (P i) z) / s.portFrame i (place (P i) z) -
        ∑ k : Fin n, a (i,k) / z^(k.val+1)) := by
  classical
  obtain ⟨D⟩ := H.shade
  have hr := hz.trans_lt D.one_lt
  have hs := hasSum_sum (s := Finset.univ) (fun j _ =>
    (D.hasSum i j.1 j.2 hr).mul_left (a j))
  convert! hs using 1
  · simp [Seed.response, Finset.sum_mul, mul_assoc, mul_left_comm (a _)]
  simp only [D.tail_eq i _ _ hr.le,mul_sub,Finset.sum_sub_distrib]
  congr 1
  · simp [Seed.mix, Finset.sum_apply, Finset.sum_div, mul_div_assoc]
  · rw [Fintype.sum_prod_type_right]
    simp [mul_ite,div_eq_mul_inv]

lemma expansion (a : ι × Fin n → ℂ) : s.Expansion P a (s.mix P a) where
  regular x hx := regular_sum (fun j _ => (H.regular _ _ (hx _)).smul _)
  poles i := by
    apply analyticAt_of_eventually_hasSum (a := s.response P a i)
    filter_upwards [closedBall_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    simpa using H.coeffs a i (mem_closedBall_zero_iff.mp hz)

lemma unique (hf : s.Expansion P a f) : f = s.mix P a := by
  have hg := H.expansion a
  apply sub_eq_zero.mp
  refine H.good.acyclic.h0 _ (fun x => ?_)
  by_cases hx : ∀ i, x ≠ (P i).center
  · exact (hf.regular x hx).sub (hg.regular x hx)
  push Not at hx
  obtain ⟨i,rfl⟩ := hx
  rw [port_regular (H.legal.sound i) (H.frame i)]
  exact ((hf.poles i).sub (hg.poles i)).congr
    (Eventually.of_forall fun z => by simp [sub_div])

lemma readings : s.Readings P where
  solves _ a := ⟨_, H.expansion a, fun _ => H.unique⟩
  coeffs hf i _ hz := by rw [H.unique hf]; exact H.coeffs _ i hz
  taylor {n} {a} {f} hf {t} ht x hx := by
    have he (k : ℕ) : t.C x k f =
        ∑ j, s.jet P t x k j.1 j.2 * a j := by
      rw [H.unique hf, Seed.mix, map_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [map_smul,H.cf_jet ht hx,smul_eq_mul,mul_comm]
    simp_rw [← he]
    exact (hf.regular x (wet_ne hx)).hasSum (ht.coord x hx) (ht.frame x hx)
  jet_hol ht _ hx := H.hol_jet ht hx
  decay := H.decay

end Sound

lemma criterion [CompactSpace S] [ConnectedSpace S] [Nonempty ι] (hp : Legal P)
    (hs : s.Frames P) :
    s.line.Acyclic ↔ ∀ (n : ℕ) (a : ι × Fin n → ℂ), ∃! f, s.Expansion P a f := by
  classical
  refine ⟨fun h => (Sound.readings ⟨hp,h,hs⟩).solves, fun h => ?_⟩
  have he i := hs i _ (P i).center_mem_disk
  constructor
  · have hex {f} (hf : ∀ x, s.line.Regular f x) : s.Expansion P (n := 0) 0 f :=
      ⟨fun x _ => hf x, fun i => by simpa using
        (port_regular (hp.sound i) (he i)).mp (hf _)⟩
    exact fun f hf => (h 0 0).unique (hex hf) (hex fun _ => regular_zero)
  let j : ι := Classical.ofNonempty
  refine h1_of_solves (centerCoord (hp.sound j)) (he j) (fun l => ?_)
  let d := fun k : ι × Fin (l+1) => if k.1 = j ∧ k.2 = Fin.last l then (1 : ℂ) else 0
  obtain ⟨f,hf⟩ := (h _ d).exists
  refine ⟨f, ?_, fun x hn => ?_⟩
  · rw [port_regular (hp.sound j) (he j)]
    refine (hf.poles j).congr ?_
    filter_upwards [closedBall_mem_nhds 0 zero_lt_one] with z hz
    have hu := mem_closedBall_zero_iff.mp hz
    rw [Pi.sub_apply, sub_div, polar_port (hp.sound j) (unitDeck (hp.sound j) hu)
      (hs j _ (placeUnit _ hu)).2 l]
    simp [d,ite_div]
  · by_cases hx : ∀ i, x ≠ (P i).center
    · exact hf.regular x hx
    push Not at hx
    obtain ⟨i,rfl⟩ := hx
    have hi : i ≠ j := fun h => hn (by rw [h])
    rw [port_regular (hp.sound i) (he i)]
    simpa [d,hi] using hf.poles i

end

def Seed.dual (s : Seed S ι) (P : ι → Port S) : Seed S ι where
  line := s.line.dual
  portFrame i := dh (coord (P i)) / s.portFrame i

lemma Seed.duality (s : Seed S ι) (P : ι → Port S) : s.Dual P (s.dual P) :=
  ⟨s.line.duality, fun _ => rfl⟩

namespace Sound

variable [CompactSpace S] (H : Sound s P) {d : Seed S ι} (hd : s.Dual P d)
include H hd

lemma dual : Sound d P := by
  refine ⟨H.legal, hd.line.acyclic H.good.acyclic, fun i x hx => ?_⟩
  rw [hd.frame i]
  exact hd.line _ _ _ (H.good.frame i _ hx) (diskCoord (H.legal.sound i) hx)

lemma recip (i j : ι) (m l : ℕ) :
    d.G P j i l m = -s.G P i j m l := by
  rw [← H.cf_pos, ← (H.dual hd).cf_pos, Seed.C, hd.frame, ← add_eq_zero_iff_eq_neg]
  apply hd.line.recip (H.chart j) (H.frame j) (H.chart i) (H.frame i)
    (fun he => by rw [center_inj H.legal he]; exact ⟨rfl,rfl⟩) (H.solves j l)
  rw [← hd.frame]
  exact (H.dual hd).solves i m

lemma recip_mat (m n : ℕ) :
    d.mat P m n = -(s.mat P n m).transpose :=
  Matrix.ext fun i j => H.recip hd j.1 i.1 j.2 i.2

variable [Fintype ι]
lemma testDual (m n : ℕ) (a : ι × Fin n → ℂ) (b : ι × Fin m → ℂ) :
    b = (d.mat P m n).mulVec a ↔
      ∀ v, ((s.mat P n m).mulVec v) ⬝ᵥ a + v ⬝ᵥ b = 0 := by
  rw [H.recip_mat hd]
  rw [Matrix.neg_mulVec, ← dotProduct_eq_iff]
  exact forall_congr' fun v => by
    rw [dotProduct_comm b, dotProduct_comm _ v, dotProduct_neg, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, add_comm, add_eq_zero_iff_eq_neg]

lemma annihilator : s.Annihilator P d where
  all n a b := by
    change _ ↔ ∀ m v, ((s.mat P n m).mulVec v) ⬝ᵥ a + v ⬝ᵥ (fun i => b i.1 i.2) = 0
    simp_rw [← H.testDual hd]
    exact ⟨fun he => by subst b; intro m; rfl,
      fun h => funext fun i => funext fun k => congrFun (h (k+1)) (i,Fin.last _)⟩
  finite n a b := H.testDual hd n n a b

end Sound

lemma book [CompactSpace S] [ImmersionExistence] [Fintype ι] (hp : Legal P) : Book P where
  chart i _ hx := diskCoord (hp.sound i) hx
  tile i := ⟨deck (P i),deck_unit (hp.sound i),rfl,fun _ _ => rfl,fun _ _ => rfl,
    place_zero _,place_image_unit _,place_core _⟩
  wet_eq := wet_eq _
  frame i := ImmersionExistence.frame (leaky_disk (hp.sound i))
  scope := scope_exists hp
  domain _ _ ht := ht.domain
  exists_good := good_exists hp
  good_genus hg := by
    obtain ⟨L,h₁,h₂⟩ := exists_degree hg
    obtain ⟨s,h,rfl⟩ := seed_exists hp h₁
    exact ⟨s,h,h₂⟩
  margin _ hs := hs.margin hp
  criterion _ hs := criterion hp hs
  readings _ hs := Sound.readings ⟨hp,hs⟩
  dual_exists s := ⟨_,s.duality _⟩
  duality _ _ hs hd := ⟨(Sound.dual ⟨hp,hs⟩ hd).good,Sound.annihilator ⟨hp,hs⟩ hd⟩

theorem Pages.of_prerequisites [ImmersionExistence] : Pages where
  germs := {
    coord_iff _ _ := coord_iff
    open_coord _ := isOpen_iff_mem_nhds.mpr fun _ hx => Coord.eventually hx
    chart := chart
    basis_frame L _ _ := L.basis_frame
    regular _ _ _ _ he := he.reg_iff
    open_frame := openFrame
  }
  genus _ := ⟨_,Line.genus _⟩
  book _ hp := MeromorphicJets.book hp

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
