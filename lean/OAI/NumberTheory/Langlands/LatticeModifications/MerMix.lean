module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeAPI

/-!
# Mixed through order m
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt Wall
variable {G : Ground} {F : FieldOver G} {n : ℕ} {E : Type}
local notation "ι" => algebraMap F.W F.Frame
variable {d d' : ℝ} {a b m : ℤ}

namespace Wall.FieldOver

lemma mixFil_anti (hd : d ≤ d') (ha : a ≤ b) : F.mixFil d' b ≤ F.mixFil d a :=
  Frame.fil_anti (div_le_div_of_nonneg_right hd
    (Real.log_nonneg (by exact_mod_cast (Fact.out : G.p.Prime).one_lt.le))) ha

lemma cast_mix (x : F.W) : ι x ∈ F.mixFil d 0 := by
  rw [Frame.algebraMap_eq]
  exact ⟨_, Laurent.fil_of x, rfl⟩

lemma mem_mix_nat {x : F.Frame} {i : ℕ} :
    x ∈ F.mixFil d i ↔ ∃ y ∈ F.level i, x - ι y ∈ F.depth d := by
  rw [Frame.mem_fil]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨y,rfl⟩ := Laurent.fil_iff.mp hz
    refine ⟨_,Ideal.mem_span_singleton.mpr ⟨y,rfl⟩,?_⟩
    rw [Frame.algebraMap_eq,map_mul,map_pow,map_natCast,← Laurent.pz_natCast]
    exact h
  · rintro ⟨y,hy,h⟩
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [Frame.algebraMap_eq,map_mul,map_pow,map_natCast,← Laurent.pz_natCast] at h
    exact ⟨_,Laurent.fil_iff.mpr ⟨z,rfl⟩,h⟩

lemma mix_nat_cast {x : F.W} {i : ℕ} : ι x ∈ F.mixFil d i ↔ x ∈ F.mixed d i := by
  rw [mem_mix_nat,mixed,Submodule.mem_sup,← F.osc.comap_depth]
  constructor
  · rintro ⟨y,hy,h⟩
    rw [← map_sub] at h
    exact ⟨x-y,h,_,hy,sub_add_cancel ..⟩
  · rintro ⟨a,ha,y,hy,rfl⟩
    exact ⟨_,hy, by rw [map_add,add_sub_cancel_right]; exact ha⟩

end Wall.FieldOver

namespace MatFamily

def Mix (F : FieldOver G) (d : ℝ) (x : MatFamily n E F.Frame) (a : ℤ) : Prop :=
  ∀ e i j, x e i j ∈ F.mixFil d a

variable {x y : MatFamily n E F.Frame}

lemma Mix.mono (h : Mix F d x b) (ha : a ≤ b) : Mix F d x a :=
  fun e i j => F.mixFil_anti le_rfl ha (h e i j)

lemma Mix.shrink (h : Mix F d' x a) (hd : d ≤ d') : Mix F d x a :=
  fun e i j => F.mixFil_anti hd le_rfl (h e i j)

lemma Mix.zero : Mix F d (0 : MatFamily n E F.Frame) a := fun _ _ _ => zero_mem _

lemma Mix.add (hx : Mix F d x a) (hy : Mix F d y a) : Mix F d (x+y) a :=
  fun _ _ _ => add_mem (hx ..) (hy ..)

lemma Mix.mul (hx : Mix F d x a) (hy : Mix F d y b) : Mix F d (x*y) (a+b) := by
  intro e i j
  rw [Pi.mul_apply,Matrix.mul_apply]
  exact sum_mem fun _ _ => Frame.mul_mem_fil (hx ..) (hy ..)

lemma Mix.cast (x : MatFamily n E F.W) : Mix F d (map ι x) 0 := fun _ _ _ => F.cast_mix _

lemma Mix.one : Mix F d (1 : MatFamily n E F.Frame) 0 := by
  rw [← map_one (map ι)]
  exact .cast _

lemma Mix.frob (hx : Mix F d x a) (s : Equiv.Perm E) :
    Mix F (G.p*d) (shiftMap s Frame.frob.toRingHom x) a := by
  intro e i j
  unfold FieldOver.mixFil
  rw [mul_div_assoc]
  exact Frame.frob_mem_fil (hx ..)

open Filter Topology

lemma Mix.of_red [Finite E]
    (h : (map (Frame.red G.p F.K) x).Fil a) : ∀ᶠ d in 𝓝 0, Mix F d x a := by
  simp only [Mix,eventually_all]
  intro e i j
  obtain ⟨s,hs,hx⟩ := Frame.fil_small_of_red (h e i j)
  have hp := Real.log_pos (by exact_mod_cast (Fact.out : G.p.Prime).one_lt : 1 < (G.p : ℝ))
  filter_upwards [gt_mem_nhds (mul_pos hs hp)] with d hd
  exact Frame.fil_anti ((div_le_iff₀ hp).mpr hd.le) le_rfl hx

lemma eventually_mix [Finite E] (x : MatFamily n E F.Frame) (d : ℝ) :
    ∀ᶠ b in atTop, Mix F d x (-b) := by
  simp only [Mix,eventually_all]
  intro e i j
  obtain ⟨b,h⟩ := Frame.exists_fil (x e i j) (d / Real.log G.p)
  filter_upwards [eventually_ge_atTop (-b)] with a ha
  exact Frame.fil_anti le_rfl (by omega) h

end MatFamily

namespace Gauge

open MatFamily

def Debt (F : FieldOver G) (d : ℝ) (x : Gauge n E F.Frame) (b : ℤ) : Prop :=
  Mix F d (matrix x) (-b) ∧ Mix F d (matrix x⁻¹) (-b)

variable {x y x' y' : Gauge n E F.Frame}

lemma Debt.mono (h : Debt F d x a) (le : a ≤ b) : Debt F d x b :=
  ⟨h.1.mono (by omega),h.2.mono (by omega)⟩

lemma Debt.shrink (h : Debt F d' x a) (le : d ≤ d') : Debt F d x a :=
  ⟨h.1.shrink le,h.2.shrink le⟩

lemma Debt.mul (hx : Debt F d x a) (hy : Debt F d y b) : Debt F d (x*y) (a+b) := by
  rw [Debt,map_mul,mul_inv_rev,map_mul]
  exact ⟨(hx.1.mul hy.1).mono (by omega),(hy.2.mul hx.2).mono (by omega)⟩

lemma Debt.cast (x : Gauge n E F.W) : Debt F d (map ι x) 0 := by
  rw [Debt,← map_inv,matrix_map,matrix_map,neg_zero]
  exact ⟨Mix.cast _,Mix.cast _⟩

lemma Debt.one : Debt F d (1 : Gauge n E F.Frame) 0 := by simpa using Debt.cast 1

lemma Debt.frob (hx : Debt F d x a) (s : Equiv.Perm E) :
    Debt F (G.p*d) (shiftMap s Frame.frob.toRingHom x) a := by
  rw [Debt,← map_inv]
  exact ⟨hx.1.frob s,hx.2.frob s⟩

lemma Congr.mix (h : Congr (F.depth d) x y) (m : ℤ) : Mix F d (matrix y - matrix x) m :=
  fun _ _ _ => Frame.ideal_le_fil (congr_iff.mp h.symm ..) _

lemma Debt.congr (hx : Debt F d x a) (h : Congr (F.depth d) x y) : Debt F d y a :=
  ⟨by simpa using (h.mix _).add hx.1,by simpa using (h.inv.mix _).add hx.2⟩

lemma Debt.coset (hx : Debt F d x a)
    (h : Coset.Close (F.depth d) (Coset.mk F.W x) (Coset.mk F.W y)) : Debt F d y a := by
  obtain ⟨z,hz⟩ := Coset.close_mk.mp h
  simpa using (hx.mul (.cast z)).congr hz

/-- Pair with debt on the first member and comparison to order m minus debt. -/
structure Blend (F : FieldOver G) (d : ℝ) (x y : Gauge n E F.Frame) (m b : ℤ) : Prop where
  debt : Debt F d x b
  sub : Mix F d (matrix y - matrix x) (m-b)

lemma Blend.mono {l} (h : Blend F d x y m a) (hl : l ≤ m) (hb : a ≤ b) :
    Blend F d x y l b :=
  ⟨h.debt.mono hb,h.sub.mono (by omega)⟩

lemma Blend.self (h : Debt F d x a) : Blend F d x x m a :=
  ⟨h, by rw [sub_self]; exact .zero⟩

lemma Blend.one : Blend F d (1 : Gauge n E F.Frame) 1 m 0 := .self .one

lemma Blend.cast {x y : Gauge n E F.W} {i : ℕ} (h : Congr (F.mixed d i) y x) :
    Blend F d (map ι x) (map ι y) i 0 := by
  refine ⟨.cast _,?_⟩
  rw [matrix_map,matrix_map,← map_sub,sub_zero]
  exact fun _ _ _ => F.mix_nat_cast.mpr (congr_iff.mp h _ _ _)

lemma Blend.mix (h : Blend F d x y m a) (hm : 0 ≤ m) :
    Mix F d (matrix y) (-a) := by
  simpa using (h.sub.mono (by omega)).add h.debt.1

lemma Blend.mul (hx : Blend F d x x' m a) (hy : Blend F d y y' m b)
    (hm : 0 ≤ m) : Blend F d (x*y) (x'*y') m (a+b) := by
  refine ⟨hx.debt.mul hy.debt,?_⟩
  rw [map_mul,map_mul,← sub_add_sub_cancel (matrix x' * _) (matrix x * matrix y'),← mul_sub,
    ← sub_mul]
  exact ((hx.sub.mul (hy.mix hm)).mono (by omega)).add ((hx.debt.1.mul hy.sub).mono (by omega))

lemma Blend.frob (h : Blend F d x y m a) (s : Equiv.Perm E) (hd : 0 ≤ d) :
    Blend F d (shiftMap s Frame.frob.toRingHom x) (shiftMap s Frame.frob.toRingHom y) m a := by
  have le : d ≤ G.p*d := le_mul_of_one_le_left hd
    (by exact_mod_cast (Fact.out : G.p.Prime).one_lt.le)
  refine ⟨(h.debt.frob s).shrink le,?_⟩
  rw [matrix_shiftMap,matrix_shiftMap,← map_sub]
  exact (h.sub.frob s).shrink le

lemma Blend.ratio (h : Blend F d x y m a) :
    Mix F d (matrix (x⁻¹*y) - 1) (m-2*a) := by
  rw [map_mul,← matrix_inv_mul_matrix x,← mul_sub]
  exact (h.debt.2.mul h.sub).mono (by omega)

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
