module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Flat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

/-- A system of compatible lines, namely all lines in a flat. -/
structure Frame (P : Type*) [Lattice P] [Zero P] [Kit P] where
  V : Type
  [add : AddCommGroup V]
  [mul : Module ℝ V]
  f : V → P
  flat : Flat f

attribute [instance] Frame.add Frame.mul

variable {P : Type*} [Lattice P] [Zero P] [Kit P]

namespace Frame

def ray (R : Frame P) (v : R.V) : ℝ → P := fun t => R.f (t • v)

@[simp] lemma ray_one (R : Frame P) (v : R.V) : R.ray v 1 = R.f v := by simp [ray]

def rays (R : Frame P) : Set (ℝ → P) := Set.range R.ray

/-- Lines that can always be added coordinatized jointly with the old frame. -/
def Good (R : Frame P) (x : ℝ → P) : Prop :=
  ∀ S : Frame P, R.rays ⊆ S.rays → ∃ T : Frame P, S.rays ⊆ T.rays ∧ x ∈ T.rays

lemma good (R : Frame P) (v : R.V) : R.Good (R.ray v) :=
  fun S h => ⟨S, Set.Subset.rfl, h ⟨v,rfl⟩⟩

namespace Good

variable {R : Frame P} {x y z : ℝ → P}

lemma one (hx : R.Good x) : ∃ S : Frame P, x ∈ S.rays := by
  obtain ⟨S,-,e⟩ := hx R Set.Subset.rfl
  exact ⟨S,e⟩

lemma both (hx : R.Good x) (hy : R.Good y) (S : Frame P) (h : R.rays ⊆ S.rays) :
    ∃ T : Frame P, S.rays ⊆ T.rays ∧ x ∈ T.rays ∧ y ∈ T.rays := by
  obtain ⟨U,g,e⟩ := hx S h
  obtain ⟨T,k,j⟩ := hy U (h.trans g)
  exact ⟨T,g.trans k,k e,j⟩

lemma pair_scale (hx : R.Good x) (hy : R.Good y) (s : ℝ) :
    pair (x s) (y 1) = s*pair (x 1) (y 1) := by
  obtain ⟨T,-,⟨v,rfl⟩,⟨w,rfl⟩⟩ := hx.both hy R Set.Subset.rfl
  rw [ray_one, ray_one]
  exact T.flat.pair_smul ..

lemma pair_seg (hx : R.Good x) (hy : R.Good y) (hz : R.Good z)
    {s} (hs : UnitSeg s) :
    pair (seg (x 1) (y 1) s) (z 1) = (1-s)*pair (x 1) (z 1)+s*pair (y 1) (z 1) := by
  obtain ⟨S,g,e⟩ := hz R Set.Subset.rfl
  obtain ⟨T,h,⟨v,rfl⟩,⟨w,rfl⟩⟩ := hx.both hy S g
  obtain ⟨u,rfl⟩ := h e
  simp only [ray_one]
  rw [T.flat.seg_eq v w hs, T.flat.pair_chord]

lemma flip (hx : R.Good x) : seg (x 1) (x (-1)) (1/2) = 0 := by
  obtain ⟨T,v,rfl⟩ := hx.one
  unfold ray
  rw [T.flat.seg_eq _ _ half]
  convert T.flat.base using 2
  module

lemma scale (hx : R.Good x) (s : ℝ) : R.Good (fun t => x (t*s)) := by
  intro S h
  obtain ⟨T,k,v,rfl⟩ := hx S h
  refine ⟨T,k,s • v,?_⟩
  ext t
  exact congrArg T.f (smul_smul ..)

lemma segment (hx : R.Good x) (hy : R.Good y) {s} (hs : UnitSeg s) :
    R.Good (fun t => seg (x t) (y t) s) := by
  intro S h
  obtain ⟨T,k,⟨v,rfl⟩,⟨w,rfl⟩⟩ := hx.both hy S h
  refine ⟨T,k,(1-s) • v + s • w,?_⟩
  ext t
  unfold ray
  rw [T.flat.seg_eq _ _ hs]
  exact congrArg T.f (by module)

lemma join (hx : R.Good x) (hy : R.Good y) :
    R.Good (fun t => fold t (x t) (y t)) := by
  intro S h
  obtain ⟨T,k,⟨v,rfl⟩,⟨w,rfl⟩⟩ := hx.both hy S h
  let m := (1/2:ℝ) • (v-w)
  refine ⟨⟨_,band T.f m,T.flat.band_flat _⟩,k.trans ?_,((1/2:ℝ) • (v+w),1),
    funext fun t => band_join T.f v w t⟩
  rintro f ⟨u,rfl⟩
  refine ⟨(u,0), ?_⟩
  ext t
  change band T.f m (t • (u,(0:ℝ))) = _
  rw [Prod.smul_mk, smul_zero, band_zero]; rfl

end Good

variable {R : Frame P} {x y z : P}

/-- Endpoints of good lines. -/
def Core (R : Frame P) (x : P) : Prop := ∃ a, R.Good a ∧ a 1 = x

lemma core (R : Frame P) (v : R.V) : R.Core (R.f v) :=
  ⟨_,R.good v,ray_one ..⟩

lemma Core.shifted (hx : R.Core x) (s : ℝ) : R.Core (shift x s) := by
  obtain ⟨a,h,rfl⟩ := hx
  refine ⟨fun t => shift (a t) (t • s), ?_, by simp⟩
  intro S g
  obtain ⟨T,k,v,rfl⟩ := h S g
  refine ⟨⟨_,_,T.flat.unit⟩, k.trans ?_, (v,s), rfl⟩
  rintro f ⟨u,rfl⟩
  exact ⟨(u,0), funext fun t => show shift (T.ray u t) (t • (0:ℝ)) = _ by simp⟩

lemma Core.zero : R.Core 0 := R.flat.base ▸ R.core 0

lemma Core.segment (hx : R.Core x) (hy : R.Core y) {s} (hs : UnitSeg s) :
    R.Core (seg x y s) := by
  obtain ⟨a,h,rfl⟩ := hx; obtain ⟨b,g,rfl⟩ := hy
  exact ⟨_,h.segment g hs,rfl⟩

lemma Core.pair_seg (hx : R.Core x) (hy : R.Core y) (hz : R.Core z) {s} (hs : UnitSeg s) :
    pair (seg x y s) z = (1-s)*pair x z + s*pair y z := by
  obtain ⟨a,h,rfl⟩ := hx; obtain ⟨b,g,rfl⟩ := hy
  obtain ⟨c,k,rfl⟩ := hz
  exact h.pair_seg g k hs

lemma Core.scale (hx : R.Core x) (s : ℝ) :
    ∃ y, R.Core y ∧ ∀ z, R.Core z → pair y z = s*pair x z := by
  obtain ⟨a,h,rfl⟩ := hx
  refine ⟨a s, ⟨_,h.scale s,by simp⟩, ?_⟩
  rintro _ ⟨b,g,rfl⟩
  exact h.pair_scale g s

lemma Core.sup (hx : R.Core x) (hy : R.Core y) : R.Core (x ⊔ y) := by
  obtain ⟨a,h,rfl⟩ := hx; obtain ⟨b,g,rfl⟩ := hy
  exact ⟨_,h.join g,by simp [fold]⟩

lemma Core.inf (hx : R.Core x) (hy : R.Core y) : R.Core (x ⊓ y) := by
  obtain ⟨a,h,rfl⟩ := hx; obtain ⟨b,g,rfl⟩ := hy
  exact ⟨_,((h.scale (-1)).join (g.scale (-1))).scale (-1),by simp [fold]⟩

lemma Core.pair_sort (hx : R.Core x) (hy : R.Core y) (hz : R.Core z) :
    pair (x ⊓ y) z + pair (x ⊔ y) z = pair x z + pair y z := by
  have e := fold_seg x y half
  rw [show (1-1/2:ℝ) = 1/2 by norm_num, fold_self] at e
  have h := hx.pair_seg hy hz half
  rw [e, (hx.inf hy).pair_seg (hx.sup hy) hz half] at h
  linear_combination 2*h

/-- Valid after refining a positive test. -/
def Dense (R : Frame P) (p : P → Prop) : Prop :=
  ∀ x, R.Core x → 0 < x → ∃ y, R.Core y ∧ 0 < y ∧ y ≤ x ∧
    ∀ z, R.Core z → 0 < z → z ≤ y → p z

lemma dense_of {p : P → Prop} (h : ∀ x, R.Core x → 0 < x → p x) :
    R.Dense p :=
  fun x hx px => ⟨x,hx,px,le_rfl, fun _ hz pz _ => h _ hz pz⟩

lemma Dense.and {p q} (h : R.Dense p) (g : R.Dense q) : R.Dense (fun x => p x ∧ q x) := by
  intro x hx px
  obtain ⟨y,hy,py,l,a⟩ := h x hx px
  obtain ⟨z,hz,pz,m,b⟩ := g y hy py
  exact ⟨z,hz,pz,m.trans l, fun _ hw pw n => ⟨a _ hw pw (n.trans m), b _ hw pw n⟩⟩

lemma Dense.imp {p q} (h : R.Dense p)
    (g : ∀ x, R.Core x → 0 < x → p x → q x) : R.Dense q := by
  intro x hx px
  obtain ⟨y,hy,py,l,a⟩ := h x hx px
  exact ⟨y,hy,py,l,fun _ hz pz n => g _ hz pz (a _ hz pz n)⟩

lemma Core.positive_diff (hx : R.Core x) (hy : R.Core y) (h : y ≤ x) :
    ∃ w, R.Core w ∧ 0 ≤ w ∧
      ∀ z, R.Core z → 2*pair w z = pair x z - pair y z := by
  obtain ⟨a,g,rfl⟩ := hy
  have n : R.Core (a (-1)) := ⟨_,g.scale (-1),by simp⟩
  refine ⟨_,hx.segment n half, (g.flip ▸ seg_mono half h le_rfl : _),
    fun z hz => ?_⟩
  rw [hx.pair_seg n hz half]
  obtain ⟨b,k,rfl⟩ := hz
  rw [g.pair_scale k]
  ring

lemma Core.dense_sup (hx : R.Core x) (hy : R.Core y) :
    R.Dense (fun z => pair (x ⊔ y) z = max (pair x z) (pair y z)) := by
  obtain ⟨w,hw,pw,d⟩ := (hx.sup hy).positive_diff hy le_sup_right
  have e : pair (x ⊔ y) w - pair x w = 0 := by
    rw [pair_sym _ w, pair_sym x]
    have k := d x hx
    have m := d _ (hx.sup hy)
    rw [pair_sym (x ⊔ y) x, pair_sym y x] at k
    rw [pair_sym y] at m
    linear_combination (m - k + pair_orth_sup x y)/2
  intro u hu pu
  have lo z (h : 0 < z) : max (pair x z) (pair y z) ≤ pair (x ⊔ y) z :=
    max_le (pair_mono le_sup_left h.le) (pair_mono le_sup_right h.le)
  rcases (le_inf pw pu.le).eq_or_lt with b|b
  · refine ⟨u,hu,pu,le_rfl,fun z hz pz l => le_antisymm ?_ (lo z pz)⟩
    have j : w ⊓ z = 0 :=
      le_antisymm ((inf_le_inf_left w l).trans b.ge) (le_inf pw pz.le)
    have k := d z hz
    rw [pair_disjoint j] at k
    exact le_trans (show _ ≤ pair y z by linarith only [k]) (le_max_right ..)
  · refine ⟨_,hw.inf hu,b,inf_le_right,fun z _ pz l => le_antisymm ?_ (lo z pz)⟩
    exact (sub_nonpos.mp
      ((pair_diff_mono le_sup_left (l.trans inf_le_left)).trans e.le)).trans (le_max_left ..)

lemma Core.le_of_dense (hx : R.Core x) (hy : R.Core y)
    (h : R.Dense (fun z => pair x z ≤ pair y z)) : x ≤ y := by
  obtain ⟨w,hw,pw,d⟩ := (hx.sup hy).positive_diff hy le_sup_right
  rcases pw.eq_or_lt with g|g
  · refine sup_eq_right.mp (eq_of_D ?_)
    have k := d y hy
    have m := d _ (hx.sup hy)
    rw [← g, zero_pair] at k m
    unfold pair at k m
    rw [D_self] at k m
    rw [D_sym y (x ⊔ y)] at m
    linarith only [k,m]
  · obtain ⟨z,hz,pz,l,e⟩ := h.and (hx.dense_sup hy) w hw g
    obtain ⟨k,m⟩ := e z hz pz le_rfl
    rw [max_eq_right k] at m
    exfalso
    linarith only [m, d z hz, pair_pos pz, pair_mono l pz.le]

end Frame
end OAI.NumberTheory.RankCircuits.Velo
