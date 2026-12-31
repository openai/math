module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Patch.Share
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Loom
import Mathlib.Tactic.FieldSimp

/-!
# Assembly of the shell list via sharing
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Silk
open Shell

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}
variable {S : Shell r K} {d : Vec r ℝ} {a : Vec r K} {D : Detector r K}

open Cap

variable {P Q : Petal S d a} {n : ℕ} {c : K}

lemma Shares.loom (hn : Shares D P Q c n) (h : D.Works S d)
    (hc : ‖c‖ = Real.exp (-D.c)) :
    ∃ f : Leaf K r → Vec r (T K r), (∀ (x y : Leaf K r) i,
      y (f x i) = D.f (D.z (P.node x)) (D.z (Q.node (y.comp Q.enlarge))) i) ∧
      Loom f D.c (n * Q.e) := by
  choose g eg hg using hn
  let f x := Q.enlarge ∘ g x
  have e (x y : Leaf K r) (i) : y (f x i) = D.f (D.z (P.node x)) (D.z (Q.node (y.comp Q.enlarge))) i :=
    eg x (y.comp Q.enlarge) i
  refine ⟨f,e, ?_, ⟨c,hc, fun x => (hg x).map Q.slip (by simp [f])⟩, Q.m, Q.pos, ?_⟩
  · intro x y i
    change ‖y (f x i)‖ ≤ _
    rw [e]
    exact (h.monic _ (h.disk _ (P.here x))).mem _ (h.disk _ (Q.here _)) i
  · intro y
    obtain ⟨x,hx⟩ := P.hue.exists_pt P.n_pos ((y.comp Q.enlarge).comp Q.color)
    refine ⟨x, fun z hz => Petal.stain ?_⟩
    rw [← hx]
    refine (Petal.bleed ?_).symm
    exact h.agree _ _ (P.here x) (Q.here _) (fun i => e x z i ▸ hz i)

variable (B : Bouquet S d a)
variable (D) (q : ℝ) (eligible : (Node r K → ℝ) → Prop)

def tile : Patch where
  I := B.I
  X := Leaf K r
  close x y := D.Close ((B.petal x.1).node x.2) ((B.petal y.1).node y.2)
  Rich i f := ∃ v, eligible v ∧ f = v ∘ (B.petal i).node
  capacity := S.degree * (q / D.n) ^ r

variable {D q eligible} {ε j : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
lemma by_tile (ht : (tile D B q eligible).HasList r ε j (j * (D.d - D.c))) :
    D.HasList S d ε j q eligible := by
  obtain ⟨ps,hps,δ,hδ,h⟩ := ht
  let node : (tile D B q eligible).Pole → Node r K := fun p => (B.petal p.1).node p.2
  refine ⟨ps.map node, ?_, ?_, δ,hδ,?_⟩
  · simp [node]
    rintro _ i z _ rfl
    exact (B.petal i).here z
  · simpa only [List.length_map,tile,mul_assoc] using hps
  intro x hx
  obtain ⟨i,y,rfl⟩ := B.cover x hx
  obtain ⟨⟨k,w⟩,e,C⟩ := h (i,y)
  refine ⟨_,(B.petal k).here w,e,fun v hv hl => ?_⟩
  obtain ⟨p,hp,z,hz,hv⟩ := C (v ∘ (B.petal k).node) ⟨_,hv,rfl⟩ ⟨w,hl⟩
  exact ⟨_, List.mem_map_of_mem (f := node) hp, _, (B.petal k).here z, hz, hv⟩

lemma tile_cost (cap : Detection K) (hr : 0 < r) (h : D.Works S d)
    {u : ℕ} (hu : 0 < u) (hq : 0 < q) (hj : 0 < j) (hd : (u+1:ℝ) * D.c < D.d)
    (i k : B.I)
    (warm : ∀ v, eligible v →
      Warm (B.petal k).ω (q * (B.petal k).m) (v ∘ (B.petal k).path))
    (hc : ‖c‖ = Real.exp (-D.c))
    (shares : Shares D (B.petal i) (B.petal k) c n) (hn : 0 < n)
    (budget : Budget r u 2 (n * (B.petal k).e) ε (q * (B.petal k).m) j) :
    (tile D B q eligible).Cost r j (j * (D.d - D.c)) k
      (((1+ε) * (B.petal k).n * (q / D.n) ^ r) / (n / (D.n : ℝ) ^ r)) := by
  let Q := B.petal k
  have he := Q.e_pos
  have hm := Q.pos
  obtain ⟨f,ef,loom⟩ := shares.loom h hc
  obtain ⟨ps,hps,δ,hδ,H⟩ := cap hr hu (mul_pos hn he) Q.width
    (mul_pos hq (Nat.cast_pos.mpr hm)) hj h.depths.1 hd h.depths.2.2.2 loom budget
  refine ⟨ps.map (fun x => (i,x)), ?_, δ,hδ,?_⟩
  · erw [List.length_map]
    have := h.pos
    refine ((le_div_iff₀ (by positivity)).mpr hps).trans_eq ?_
    have factor : (Q.n : ℝ) * Q.e = Q.m ^ r := by exact_mod_cast Q.factor
    rw [mul_pow, ← factor, Nat.cast_mul, div_pow]
    unfold Q at *
    field_simp
  · rintro _ ⟨v,hv,rfl⟩ ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := Q.slip.exists_pt he y
    obtain ⟨x,hx,w,e,s⟩ := H _ (warm v hv) _ (spin z) (by rwa [Function.comp_apply,Q.walk])
    refine ⟨(i,x), List.mem_map_of_mem hx, w.comp Q.enlarge, ?_, ?_⟩
    · exact fun l => ef x w l ▸ e l
    rwa [Function.comp_apply,Q.walk] at s

open Filter Topology

def Purse (r u : ℕ) (ε : ℝ) : Prop :=
  ∀ p > 1, ∀ d > 0, ∀ s > 0, ∀ᶠ j in 𝓝[>] (0 : ℝ), Nonempty (Budget r u p d ε s j)

set_option backward.isDefEq.respectTransparency.types false in
lemma weave (cap : Detection K) (hr : 0 < r) (h : D.Works S d) (hε : 0 < ε)
    {u} (hu : 0 < u) (hb : Purse r u ε)
    (hq : 0 < q) (hd : (u+1:ℝ) * D.c < D.d)
    (warm : ∀ k v, eligible v →
      Warm (B.petal k).ω (q * (B.petal k).m) (v ∘ (B.petal k).path)) :
    ∀ᶠ j in 𝓝[>] (0 : ℝ), D.HasList S d ε j q eligible := by
  let p := tile D B q eligible
  let : Fintype p.I := B.fin
  obtain ⟨c,hc⟩ := h.depths.2.2.1
  choose m hm using fun i k => shares h (B.petal i) (B.petal k) hc
  have := h.pos
  let w (i k) : ℝ := m i k / (D.n : ℝ) ^ r
  have wp (i k) : 0 < w i k ↔ 0 < m i k :=
    (div_pos_iff_of_pos_right (by positivity)).trans Nat.cast_pos
  let cost (k) := (1+ε) * (B.petal k).n * (q / D.n) ^ r
  let sh : p.Sharing := {
    w := w
    nn := by intros; unfold w; positivity
    total i := by
      unfold w
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast shares_total h B (hm i) hc
    positive i k := by
      rw [wp]
      obtain ⟨x⟩ := leaf_exists K r
      exact ⟨fun h' => ⟨x, ((hm i k).iff h hc x).mp h'⟩,
        fun ⟨x,h'⟩ => ((hm i k).iff h hc x).mpr h'⟩
    share := fun {i k} hi x => ((hm i k).iff h hc x).mp ((wp i k).mp hi)
    equiv := h.equiv.comap (fun x : p.Pole => ⟨_,(B.petal x.1).here x.2⟩)
  }
  have fees : ∀ᶠ j in 𝓝[>] (0 : ℝ), ∀ i k, 0 < w i k →
      p.Cost r j (j * (D.d - D.c)) k (cost k / w i k) := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro k
    by_cases hw : 0 < w i k
    · have mpos := (wp i k).mp hw
      filter_upwards [self_mem_nhdsWithin, hb 2 (by decide) _
        (mul_pos mpos (B.petal k).e_pos) _ (mul_pos hq (Nat.cast_pos.mpr (B.petal k).pos))]
        with j hj ⟨budget⟩ _
      exact tile_cost B cap hr h hu hq hj hd i k (warm k) hc (hm i k) mpos budget
    · exact Eventually.of_forall (by simp [hw])
  filter_upwards [fees] with j hj
  refine by_tile B (sh.hasList (b := cost) (by intros; unfold cost; positivity) ?_ hj)
  change ∑ k : B.I, cost k ≤ (1+ε) * (S.degree * (q / D.n) ^ r)
  unfold cost
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← mul_assoc]
  gcongr
  exact B.sum

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk
