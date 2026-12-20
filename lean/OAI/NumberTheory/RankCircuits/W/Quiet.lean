module

public import OAI.NumberTheory.RankCircuits.W.Digit

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

variable {p : Nat.Primes}

namespace W

open Real Filter Topology

variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

/-- Small in tilt residue through k digits. -/
def hush (k : ℕ) : Ideal (W p A) where
  carrier := {x | ∃ h > 0, Deep k h x}
  zero_mem' := ⟨1,one_pos,deep_zero⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    exact ⟨min a b,lt_min ha hb,(hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))⟩
  smul_mem' := by
    rintro x y ⟨b,hb,hy⟩
    exact ⟨b,hb,hy.mul_left x⟩

lemma mem_hush {k : ℕ} {x : W p A} : x ∈ hush k ↔ ∃ h > 0, Deep k h x := Iff.rfl

lemma hush_one (x : W p A) : x ∈ hush 1 ↔ ‖ghost 0 x‖ < 1 := by
  rw [mem_hush]
  constructor
  · rintro ⟨h,hh,hx⟩
    exact hx.norm_le.trans_lt (max_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))
      (by rw [pow_one]; exact inv_lt_one_of_one_lt₀ (q_gt p)))

  · intro hx
    have g : ∀ᶠ h in 𝓝 (0 : ℝ), ‖ghost 0 x‖ ≤ exp (-h) :=
      (show Continuous (fun h => exp (-h)) by fun_prop).continuousAt.eventually
        (le_mem_nhds (by simpa))
    have g' := g.and (ge_mem_nhds (log_pos p))
    have d : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,hx,hp⟩ := (d.and
      (g'.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨h,hh,deep_succ.mpr ⟨(high_ghost (j:=0) (by simpa using hp)).mpr (by simpa),deep_empty⟩⟩

end W

namespace Spectrum

open W Set
open scoped Pointwise

variable {S : Scene} {α : Type} {k : ℕ}

lemma Model.e_hush {M : Model S (Cp p)} (F : Frame S) (U : Set F.M)
    {x : W p M.A} (hx : x ∈ hush k) :
    M.wact.e F U x ∈ hush k :=
  let ⟨a,ha,h⟩ := mem_hush.mp hx
  mem_hush.mpr ⟨a,ha,Model.deep_e F U h⟩

namespace World

variable {w : World S p α} {f g : α → Ainf p}

lemma quiet_iff_hush :
    w.QuietThrough f k ↔
      ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
        w.proj F U f ∈ hush k := by
  simp only [QuietThrough,mem_hush]


lemma quiet_iff_slab (F : Frame S) :
    w.QuietThrough f k ↔ ∀ b : Band, w.proj F (F.slab b) f ∈ hush k := by
  rw [quiet_iff_hush]
  constructor
  · exact fun h b => h F _ (F.slab_cell b) ⟨_,_,b.pos,Subset.rfl⟩
  · intro h G U hu hb
    obtain ⟨b,sub⟩ := (hb.window hu).bounded
    change w.M.wact.e G U _ ∈ _
    rw [← w.M.wact.e_subset G hu (G.slab_cell b) sub,
      w.M.wact.cross_eq (G.slab_tandem F b)]
    exact Model.e_hush G U (h b)

private lemma quiet_const (r : Ainf p) : w.QuietThrough (fun _ => r) k := by
  rw [quiet_iff_hush]
  intro F U hu hb
  change w.M.wact.e F U (w.x.wval (algebraMap _ _ r)) ∈ _
  rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,
    w.M.wact.one_zero F hu hb.zero_notMem,smul_zero]
  exact Ideal.zero_mem _

private lemma quiet_mul (hw : w.Forward) (hf : w.QuietThrough f k) (hg : w.QuietThrough g k) :
    w.QuietThrough (f*g) k := by
  rw [quiet_iff_hush] at *
  intro F U hu hb
  change w.M.wact.e F U (w.x.wval _) ∈ _
  rw [map_mul]

  have bh := hb.hBd
  obtain ⟨a,b,ha,h⟩ := hb
  have ht : 0 < a/4 := by positivity
  refine w.M.wact.mesh_mul F (hw.wval F f) (hw.wval F g) hu bh ht
    (· ∈ hush k) (Ideal.zero_mem _) (fun _ _ => Ideal.add_mem _) ?_
  rintro V X hV hX _ _ c d hc hd ⟨q,hq,e⟩
  apply Model.e_hush
  have test {c} {V : Set F.M} (g : ∀ r ∈ V, |r.fst-c| < a/4)
      (gt : a/4 < c) : PosBand V := by
    refine ⟨c-a/4,c+a/4,by linarith,fun r hr => ?_⟩
    constructor <;> linarith [abs_lt.mp (g r hr)]
  rcases lt_or_ge (a/4) c with hi|hi
  · exact Ideal.mul_mem_right _ _ (hf F V hV (test hc hi))
  · exact Ideal.mul_mem_left _ _ (hg F X hX (test hd (by linarith [(h hq).1,abs_lt.mp e])))

def quietRing (hw : w.Forward) (k : ℕ) : Subring (α → Ainf p) where
  carrier := {f | w.QuietThrough f k}
  zero_mem' := quiet_const 0
  one_mem' := quiet_const 1
  mul_mem' := quiet_mul hw
  add_mem' := by
    simp only [mem_ofPred_eq,quiet_iff_hush,map_add]
    intro _ _ hf hg F U hu hb
    exact Ideal.add_mem _ (hf F U hu hb) (hg F U hu hb)
  neg_mem' := by
    simp only [mem_ofPred_eq,quiet_iff_hush,map_neg]
    intro _ hf F U hu hb
    exact Submodule.neg_mem _ (hf F U hu hb)


lemma mem_quietRing (hw : w.Forward) : f ∈ quietRing hw k ↔ w.QuietThrough f k := Iff.rfl

lemma quiet_integer (hw : w.Forward) (x : α → ℤ) (hx : w.QuietThrough (fun i => x i) k)
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j)
    (n : ℕ) : w.QuietThrough f n := by
  intro F U hu hb
  obtain ⟨d,hd,h⟩ := QuietThrough.hit (l := .shell p F 1 one_pos k) hx
  have s := slope_digit hw x (h.slope hw hd.le (fun _ _ => map_intCast ..)) f hf n
  have bh := hb.hBd
  obtain ⟨a,_,ha,e⟩ := hb
  exact ⟨a*d,mul_pos ha hd,s.deep U hu bh _ (fun q hq => by
    rw [zero_add]; exact mul_le_mul_of_nonneg_right (e hq).1.le hd.le)⟩

variable [Finite α] {ι X : Type*}

lemma quiet_residue_tuple (hw : w.Forward) (x : ι → α → ℤ) (k : ι → ℕ)
    (hx : ∀ i, w.QuietThrough (fun j => x i j) (k i))
    (z : α → X)
    (hz : ∀ j j', (∀ i, x i j ≡ x i j' [ZMOD (p.val : ℤ)^(k i)]) → z j = z j') :
    w.Quiet z := by
  intro f n
  apply interpolate (quietRing hw n) (fun r => quiet_const r)
  intro j j' h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hz j j') (fun e => h (congrArg f e)))

  classical
  unfold Int.ModEq at hi
  refine ⟨fun a => if x i j % (p.val:ℤ)^k i = x i a % (p.val:ℤ)^k i then 1 else 0,
    quiet_integer hw _ (hx i) _ ?_ n, by simp [hi]⟩
  intro a b e
  unfold Int.ModEq at e
  rw [e]

lemma quiet_of_separation (hw : w.Forward) (z : α → X)
    (hz : ∀ i j, z i ≠ z j → ∃ g, w.QuietThrough g 1 ∧ IsUnit (g i - g j)) :
    w.Quiet z := by
  classical
  let x (r : X) (i : α) : ℤ := if z i = r then 1 else 0
  apply quiet_residue_tuple hw x (fun _ => 1)
  · intro r
    apply interpolate (quietRing hw 1) (fun s => quiet_const s)
    intro i j h
    exact hz i j (by rintro e; apply h; simp [x,e])
  · intro i j h
    by_contra g
    have h' := h (z j)
    rw [pow_one,Int.modEq_iff_dvd] at h'
    simp [x,g] at h'

    have d : p.val ∣ 1 := by exact_mod_cast h'
    exact p.prop.ne_one (Nat.dvd_one.mp d)

lemma quiet_residue_Cp (hw : w.Forward) (x : ι → α → Cp p) (hx : ∀ i j, ‖x i j‖ ≤ 1)
    (F : Frame S) (hs : ∀ i (b : Band),
        w.N ((Word.leaf (x i)).cut F _ (F.slab_cell b)) < 1)
    (z : α → X)
    (hz : ∀ j j', (∀ i, ‖x i j - x i j'‖ < 1) → z j = z j') :
    w.Quiet z := by
  apply quiet_of_separation hw
  intro j j' h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hz j j') h)
  choose g _ hg using fun a => teich_exists _ (hx i a)
  refine ⟨g,(quiet_iff_slab F).mpr (fun b => ?_),?_⟩
  · rw [hush_one]
    change ‖ghost 0 (w.M.wact.e F _ (w.x.wval g))‖ < 1
    rw [w.M.ghost_e F (F.slab_cell b),zpow_zero,one_smul,w.x.ghost_wval]
    simp only [hg]
    exact hs i b
  · rw [unit_ghost _ 0]
    refine le_antisymm (norm_ghost_le _ _) ?_
    rw [map_sub,hg,hg]
    exact not_lt.mp hi

end World
end Spectrum
end OAI.NumberTheory.RankCircuits
