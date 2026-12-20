module
public import OAI.NumberTheory.RankCircuits.LT.Base.Spot

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace B

lemma norm_le_spots {x : B K r} {b : ℝ} :
    ‖x‖ ≤ b ↔ ∀ v : Spot K r, ‖v.read x‖ ≤ b :=
  ⟨fun h v => (Spot.norm_read v.of_rep x).le.trans ((norm_apply_le _ _).trans h),
    fun h => norm_le_iff.mpr fun a => (Spot.norm_read (a:=a) rfl x).ge.trans (h _)⟩

lemma ext_spot {x y : B K r} (h : ∀ v : Spot K r, v.read x = v.read y) : x = y := by
  apply sub_eq_zero.mp
  rw [← norm_le_zero_iff, norm_le_spots]
  simp [h]

lemma spot_surjective (z : ∀ v : Spot K r, v.F) :
    ∃ x : B K r, ∀ v, v.read x = z v := by
  choose X hX using fun v => Spot.read_surjective v (z v)
  refine ⟨mk (fun a => X (Spot.of r a) a) (fun g a => ?_), fun v => ?_⟩
  · rw [Spot.of_smul, equiv]
  · apply v.embed.injective
    rw [v.embed_read, ← hX v, v.embed_read, mk_apply, Spot.of_rep]

def split (r : Row) : B K r ≃ₐ[Ground r] (∀ v : Spot K r, v.F) :=
  AlgEquiv.ofBijective
    { toRingHom := RingHom.pi (fun v : Spot K r => v.read)
      commutes' := fun c => funext fun v => v.read_algebraMap c }
    ⟨fun _ _ h => ext_spot (congrFun h),
     fun z => (spot_surjective z).imp fun _ h => funext h⟩

lemma split_apply (x : B K r) (v : Spot K r) : split r x v = v.read x := by rfl

lemma isometry_split : Isometry (split r (K:=K)) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact eq_of_forall_ge_iff (fun b => by rw [pi_norm_le_iff_of_nonempty, norm_le_spots]; simp [split_apply])

lemma tendsto_spot {ι : Type*} {l : Filter ι} {f : ι → B K r} {x : B K r} :
    Tendsto f l (𝓝 x) ↔ ∀ v : Spot K r, Tendsto (fun i => v.read (f i)) l (𝓝 (v.read x)) := by
  rw [isometry_split.isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

end B

namespace Spot

variable (v : Spot K r)
def post : v.F →* B K r :=
  (B.split r).symm.toRingEquiv.toMonoidHom.comp (MonoidHom.mulSingle _ v)

def send : v.F →ₙ+* B K r where
  toFun x := (B.split r).symm (Pi.single v x)
  map_zero' := by simp
  map_add' x y := by rw [Pi.single_add, map_add]
  map_mul' x y := by rw [Pi.single_mul, map_mul]

private lemma read_post' (x : v.F) (w : Spot K r) :
    w.read (v.post x) = Pi.mulSingle v x w := by
  rw [← B.split_apply]
  exact congrFun ((B.split r).apply_symm_apply _) _

private lemma read_send' (x : v.F) (w : Spot K r) :
    w.read (v.send x) = Pi.single v x w := by
  rw [← B.split_apply]
  exact congrFun ((B.split r).apply_symm_apply _) _

@[simp] lemma read_post (x : v.F) : v.read (v.post x) = x := by simp [read_post']
@[simp] lemma read_send (x : v.F) : v.read (v.send x) = x := by simp [read_send']

variable {v}
lemma read_post_of_ne {w : Spot K r} (h : w ≠ v) (x : v.F) : w.read (v.post x) = 1 := by
  simp [read_post', h]
lemma read_send_of_ne {w : Spot K r} (h : w ≠ v) (x : v.F) : w.read (v.send x) = 0 := by
  simp [read_send', h]

variable (v)

lemma post_eq (x : v.F) : v.post x = v.send x + 1 - v.send 1 := by
  refine B.ext_spot fun w => ?_
  by_cases h : w = v
  · subst w; simp
  · simp [read_post_of_ne h, read_send_of_ne h]

@[simp] lemma norm_send (x : v.F) : ‖v.send x‖ = ‖x‖ := by
  apply eq_of_forall_ge_iff
  intro a
  rw [B.norm_le_spots]
  refine ⟨fun h => by simpa using h v, fun h w => ?_⟩
  by_cases e : w = v
  · subst w; simpa
  · simpa [read_send_of_ne e] using (norm_nonneg _).trans h

lemma send_isometry : Isometry v.send :=
  Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, ← map_sub, norm_send, ← dist_eq_norm]

@[fun_prop] lemma continuous_send : Continuous v.send := v.send_isometry.continuous
@[fun_prop] lemma continuous_post : Continuous v.post := by
  simp_rw [show (v.post : v.F → _) = _ from funext v.post_eq]
  fun_prop

variable {v} {w : Spot L r} (f : K →+* L) (h : w.under f = v)
include h

lemma norm_read_map (x : B K r) :
    ‖w.read (B.map r f x)‖ = ‖v.read x‖ := by
  rw [norm_read w.of_rep, B.map_apply]
  have hx : of r (w.rep.comp f) = v := by rw [← under_of, of_rep, h]
  exact (norm_read hx x).symm

private lemma read_map_eq {x y : B K r} (e : v.read x = v.read y) :
    w.read (B.map r f x) = w.read (B.map r f y) := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← map_sub, ← map_sub, norm_read_map f h, map_sub, e]
  simp

def map : v.F →+* w.F where
  toFun x := w.read (B.map r f (v.send x))
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' _ _ := by simp
  map_one' := by
    rw [read_map_eq f h (y:=1) (by simp)]
    simp

@[simp] lemma map_read (x : B K r) :
    map f h (v.read x) = w.read (B.map r f x) :=
  read_map_eq f h (v.read_send _)

@[simp] lemma map_diag (x : K) : map f h (v.diag x) = w.diag (f x) := by
  rw [← read_diag, map_read, B.map_diag, read_diag]

@[simp] lemma map_norm (x : v.F) : ‖map f h x‖ = ‖x‖ := by
  exact (norm_read_map f h (v.send x)).trans (by simp)

lemma map_isometry : Isometry (map f h) :=
  Isometry.of_dist_eq fun _ _ => by rw [dist_eq_norm, ← map_sub, map_norm, ← dist_eq_norm]

@[fun_prop] lemma continuous_map : Continuous (map f h) := (map_isometry f h).continuous


lemma map_algebraMap (c : Ground r) : map f h (algebraMap _ _ c) = algebraMap _ _ c := by
  refine DenseRange.induction_on (Ground.dense r) c
    (isClosed_eq ((continuous_map f h).comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))
    (fun q => by simp)
