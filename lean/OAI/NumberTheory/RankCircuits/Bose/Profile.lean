module

public import OAI.NumberTheory.RankCircuits.Bose.Extrusion
public import OAI.NumberTheory.RankCircuits.Bose.Linearize
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Web fees on profiles -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Homogenized term and profile gain over row, at score weight a. -/
def linear (p : Pair E) (k : E) (a : ℝ) := ⟪p.site,k⟫ + p.score*a

def excess (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :=
  (insert r F).sup' (by simp) fun p => linear p k a - linear r k a

def gain (r : Pair E) (F : Finset (Pair E)) (k : E) := excess r F k 1

lemma gain_eq (r : Pair E) (F : Finset (Pair E)) (k : E) :
    gain r F k = ((insert r F).sup' (by simp) fun p => p.profile k) - r.profile k := by
  rw [Finset.apply_sup'_eq_sup'_comp _ (· - r.profile k)
    (fun x y => (show Monotone (· - r.profile k) from fun _ _ h => sub_le_sub h le_rfl).map_sup x y)]
  simp [gain,excess,linear,Pair.profile,add_comm]

variable {r p : Pair E} {F : Finset (Pair E)}

lemma le_excess (hp : p ∈ insert r F) (k : E) (a : ℝ) :
    linear p k a - linear r k a ≤ excess r F k a :=
  Finset.le_sup' (fun q => linear q k a - linear r k a) hp

lemma excess_nonneg (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :
    0 ≤ excess r F k a := by
  simpa using le_excess (Finset.mem_insert_self r F) k a

lemma excess_attain (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :
    ∃ p ∈ insert r F, excess r F k a = linear p k a - linear r k a :=
  Finset.exists_mem_eq_sup' _ _

@[simp] lemma excess_insert (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ) :
    excess r (insert r F) k a = excess r F k a := by simp [excess]

lemma excess_smul (r : Pair E) (F : Finset (Pair E)) (k : E) (a : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    excess r F (t • k) (t*a) = t * excess r F k a := by
  unfold excess
  rw [Finset.apply_sup'_eq_sup'_comp _ (t * ·)
    ((show Monotone (t * ·) from fun _ _ h => mul_le_mul_of_nonneg_left h ht).map_sup)]
  refine Finset.sup'_congr _ rfl (fun p _ => ?_)
  simp only [Function.comp_apply,linear,real_inner_smul_right]
  ring

lemma excess_continuous {α : Type} [TopologicalSpace α] {k : α → E} {a : α → ℝ}
    (hk : Continuous k) (ha : Continuous a) :
    Continuous fun x => excess r F (k x) (a x) :=
  Continuous.finset_sup'_apply (f := fun p x => linear p (k x) (a x) - linear r (k x) (a x))
    _ (fun _ _ => by unfold linear; fun_prop)

lemma gain_continuous (r : Pair E) (F : Finset (Pair E)) : Continuous (gain r F) :=
  excess_continuous continuous_id continuous_const

lemma Good.cone (hf : Good r F) : ∃ C : ℝ, 0 < C ∧
    ∀ k a, C * ‖k‖ ≤ a → excess r F k a = 0 := by
  let ratio (p : Pair E) := ‖p.site - r.site‖ / (r.score - p.score)
  obtain ⟨C,h0,h⟩ : ∃ C, 0 < C ∧ (Insert.insert r F).sup' (by simp) ratio < C :=
    (exists_gt (max (0:ℝ) _)).imp fun _ => max_lt_iff.mp
  refine ⟨C,h0,fun k a ha => le_antisymm ?_ (excess_nonneg ..)⟩
  obtain ⟨p,hp,e⟩ := excess_attain r F k a
  rw [e]
  rcases hf.insert p hp with hp' | rfl
  · have hv := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sub_pos.mpr hp')).mp ((Finset.le_sup' ratio hp).trans h.le))
      (norm_nonneg k)
    have hi := real_inner_le_norm (p.site-r.site) k
    rw [inner_sub_left] at hi
    unfold linear
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp'.le)]
  · simp

lemma Good.gain_zero (hf : Good r F) : ∃ ε : ℝ, 0 < ε ∧
    ∀ k, ‖k‖ ≤ ε → gain r F k = 0 :=
  let ⟨C,hC,h⟩ := hf.cone
  ⟨1/C, by positivity, fun k hk => h _ _ (by rw [mul_comm]; exact (le_div_iff₀ hC).mp hk)⟩

namespace Heat

variable {ι : Type*} {K S : Type} [Field K] (L : Heat ι E K S) [Price.Geometry]

private def free (r : Pair E) (F : Finset (Pair E)) (p : Pair E) : Prop :=
  (p.score < r.score ∨ p = r) ∧
  ∀ G, Good r G → F ⊆ G → L.U r (insert p G) ≤ L.U r G

omit [InnerProductSpace ℝ E] [Price.Geometry] in
private lemma free_mem (hf : Good r F) (hp : p ∈ insert r F) : L.free r F p := by
  refine ⟨hf.insert _ hp,fun G _ h => ?_⟩
  rcases Finset.mem_insert.mp hp with rfl | h'
  · rw [L.U_insert]
  · rw [Finset.insert_eq_of_mem (h h')]

private lemma free_mix {q z : Pair E}
    (hp : L.free r F p) (hq : L.free r F q)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hs : z.site = (1-t) • p.site + t • q.site)
    (he : z.score ≤ (1-t)*p.score + t*q.score) :
    L.free r F z := by
  have hz : z.score < r.score ∨ z = r := by
    obtain ⟨a,b⟩ := ht
    rcases hp.1 with hl|ep <;> rcases hq.1 with hl'|eq
    · left; nlinarith
    · rw [eq] at he; left; nlinarith
    · rw [ep] at he; left; nlinarith
    · rw [ep,eq] at he hs
      rw [← add_smul, sub_add_cancel, one_smul] at hs
      exact (show z.score ≤ r.score by linarith).lt_or_eq.imp_right (Pair.ext hs)
  refine ⟨hz,fun G hg h => ?_⟩
  have good x (hx : x.score < r.score ∨ x=r) : Good r (insert x G) := by
    simpa [Good,hx] using hg
  refine (L.U_mix _ _ _ (good p hp.1) (good q hq.1) (good z hz) ⟨ht.1.le,ht.2.le⟩ ?_).trans ?_
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hm
    · exact ⟨p,by simp,q,by simp,hs,he⟩
    · exact ⟨w,by simp [hm],w,by simp [hm],by module,by linarith⟩
  · nlinarith [hp.2 G hg h,hq.2 G hg h,ht.1,ht.2]

variable [FiniteDimensional ℝ E]

private lemma free_of_le (hf : Good r F)
    (hle : ∀ k a, 0 ≤ a → linear p k a - linear r k a ≤ excess r F k a) :
    L.free r F p := by
  let J : Set (E × ℝ) := (fun q => (q.site,q.score)) '' (↑(insert r F) : Set (Pair E))
  let R := ({p.site} : Set E) ×ˢ Set.Ici p.score
  suffices h : ¬ Disjoint (convexHull ℝ J) R by
    obtain ⟨⟨x,b⟩,hx,hx',hb⟩ := Set.not_disjoint_iff.mp h
    have e : p.site = x := (Set.mem_singleton_iff.mp hx').symm
    have hc : convexHull ℝ J ⊆ {z | L.free r F ⟨z.1,z.2⟩} := by
      apply convexHull_min
      · rintro _ ⟨q,hq,rfl⟩
        exact L.free_mem hf hq
      · rw [convex_iff_pairwise_pos]
        intro x hx y hy _ s t hs ht hst
        obtain rfl : s = 1-t := by linarith
        exact L.free_mix hx hy ⟨ht, by linarith⟩ rfl le_rfl
    have hq := hc hx
    exact L.free_mix hq hq (t:=1/2) ⟨by norm_num,by norm_num⟩
      (by simpa [← add_smul]) (by simpa [← add_mul] using hb)

  intro hd
  have hJ : J.Finite := (Finset.finite_toSet _).image _
  obtain ⟨f,u,v,hf1,hu,hf2⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ..) (hJ.isCompact_convexHull ℝ)
    ((convex_singleton _).prod (convex_Ici _))
    (isClosed_singleton.prod isClosed_Ici) hd
  have hp := hf2 (p.site,p.score) ⟨rfl,Set.self_mem_Ici⟩
  let a := f (0,1)
  have ha : 0 ≤ a := by
    by_contra! hn
    let b := (v - f (p.site,p.score)) / a
    have hb : 0 ≤ b := div_nonneg_of_nonpos (sub_nonpos.mpr hp.le) hn.le
    have h := hf2 ((p.site,p.score) + b • ((0,1) : E × ℝ)) (by simp [hb])
    rw [map_add,map_smul,smul_eq_mul,show b * _ = _ from div_mul_cancel₀ _ hn.ne] at h
    linarith
  let k := (InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have e (q) : linear q k a = f (q.site,q.score) := by
    rw [linear,real_inner_comm, InnerProductSpace.toDual_symm_apply]
    change f (q.site,0) + q.score • f (0,1) = _
    rw [← map_smul, ← map_add]; simp
  obtain ⟨q,hq,eq⟩ := excess_attain r F k a
  have h := hle k a ha
  rw [eq,e p,e q] at h
  linarith [hf1 (q.site,q.score) (subset_convexHull ℝ J ⟨q,hq,rfl⟩)]

lemma U_excess_mono {G : Finset (Pair E)} (hf : Good r F) (hg : Good r G)
    (hle : ∀ k a, 0 ≤ a → excess r G k a ≤ excess r F k a) :
    L.U r G ≤ L.U r F := by
  have h (p) (hp : p ∈ G) : L.free r F p :=
    L.free_of_le hf (fun k a ha => (le_excess (Finset.mem_insert_of_mem hp) ..).trans (hle k a ha))
  refine (L.U_mono (hg.union hf) Finset.subset_union_left).trans ?_
  clear hle
  induction G using Finset.induction with
  | empty => exact (by simp)
  | insert p H _ ih =>
    have hh := hg.subset (Finset.subset_insert p H)
    rw [Finset.insert_union]
    exact ((h p (by simp)).2 _ (hh.union hf) Finset.subset_union_right).trans
      (ih hh fun q hq => h q (Finset.mem_insert_of_mem hq))

end Heat


lemma excess_sweep (hr : r ∈ F) (u : Pair E) (k : E) (a : ℝ) :
    excess r (F ∪ F.image (sweep u 1)) k a =
      excess r F k a + max (linear u k a) 0 := by
  let G := F ∪ F.image (sweep u 1)
  have e p : linear (sweep u 1 p) k a = linear p k a + linear u k a := by
    simp [linear,sweep,inner_add_left]; ring
  apply le_antisymm
  · obtain ⟨p,hp,ep⟩ := excess_attain r G k a
    rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ hr)] at hp
    rw [ep]
    rcases Finset.mem_union.mp hp with h | h
    · exact (le_excess (Finset.mem_insert_of_mem h) ..).trans
        (le_add_of_nonneg_right (le_max_right ..))
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      rw [e]
      have hx := le_excess (r:=r) (Finset.mem_insert_of_mem hq) k a
      linarith [le_max_left (linear u k a) 0]
  · obtain ⟨q,hq,eq⟩ := excess_attain r F k a
    rw [Finset.insert_eq_of_mem hr] at hq
    have h1 : q ∈ G := Finset.mem_union_left _ hq
    have h2 : sweep u 1 q ∈ G := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
    rw [eq,add_max,add_zero]

    refine max_le ?_ (le_excess (Finset.mem_insert_of_mem h1) ..)
    rw [sub_add_eq_add_sub, ← e]
    exact le_excess (Finset.mem_insert_of_mem h2) ..
