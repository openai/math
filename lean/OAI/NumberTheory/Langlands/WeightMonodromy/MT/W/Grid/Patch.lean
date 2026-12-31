module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Grid

/-!
# Local success at an output point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Filter Analysis.Langlands.Square Set

namespace Grid

variable {i : Face} {s t : Set Angle} {f g h : Image}
variable {b δ : ℝ} {e d : Angle × ℝ → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

structure Funded (b : ℝ) (s : Set Angle) (f : Image) (q : Image) : Prop extends Frame q where
  energy : EnergyLE q b
  sector : ∀ᵐ x ∂rays, x.1 ∈ s → q x ≤ f x

private lemma cut_frame {R : ℝ} (v : Tent f) (hr : 0 < R)
    (cut : ∀ x, R < radius x → f x ≤ 0) : Frame f := by
  obtain ⟨g,v',le⟩ := v.beam
  refine (v'.frame 2 hr 0).of_le v.sails.continuous.aemeasurable
    (.of_forall v.nn) (.of_forall fun x => ?_)
  rw [lit_apply]
  split
  · simpa [spread,W.fee] using le x
  · exact cut _ (by grind)

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
lemma zero_row {u : I → J → Profile} {a : I → J → ℝ}
    (ne : s.Nonempty) (ok : Budget s f e) {R} (hr : 0 < R)
    (w : ∀ x : Request s R, ∃ i, ∀ j, Pay b δ e (u i j) (a i j) x) :
    ∃ i, ∀ j, 0 < a i j := by
  obtain ⟨x,k⟩ := ne
  obtain ⟨i,h⟩ := w (some ⟨(x,0),k,le_rfl,hr.le⟩)
  exact ⟨i, by simpa [Pay,fee,ok.zero x k] using h⟩

lemma funded (hb : 0 < b) (hδ : 0 < δ) (ok : Budget s f e)
    (u : I → J → Profile) (a : I → J → ℝ)
    (w : ∀ x : Request s (b/δ), ∃ i, ∀ j, Pay b δ e (u i j) (a i j) x) :
    let q := canopy (fun i => bouquet (fun j => sharp (u i j) (a i j)))
    Tent q → Funded b s f q := by
  intro q v
  have aux x y (nn : 0 ≤ y) (i)
      (le : ∀ j, fee (u i j) (here x) - a i j ≤ y) :
      radius x * q x ≤ y := by
    have iff := fun z => le_div_iff₀' (radius_pos x) (a := z) (b := y)
    refine (iff _).mp (le_trans (canopy_le _ i x)
      (max_le ((bouquet_le ..).mpr ?_) (div_nonneg nn (radius_pos x).le)))
    exact fun j => (iff _).mpr (by rw [← money]; exact le j)
  have roof x y (nn : 0 ≤ y) (h : b - radius x * δ ≤ y) :
      radius x * q x ≤ y := by
    obtain ⟨i,r⟩ := w none
    apply aux x y nn i
    intro j
    have k : Roof _ _ _ _ := r j
    rw [k.1]
    simp only [fee,here]
    linarith [k.2]
  have cut x (h : b/δ < radius x) : radius x * q x ≤ 0 :=
    roof x _ le_rfl (sub_nonpos.mpr ((div_lt_iff₀ hδ).mp h).le)
  refine ⟨cut_frame v (div_pos hb hδ) (fun x k =>
    nonpos_of_mul_nonpos_right (cut x k) (radius_pos x)),
    .of_forall (fun x => roof x _ hb.le (sub_le_self _ (mul_pos (radius_pos x) hδ).le)),
    ?_⟩
  filter_upwards [ok.paid] with x p m
  have n := ok.nonneg _ m _ (radius_pos x).le
  refine (mul_le_mul_iff_right₀ (radius_pos x)).mp (le_trans ?_ (p m))
  rcases lt_or_ge (b/δ) (radius x) with h|h
  · exact (cut x h).trans n
  obtain ⟨i,r⟩ := w (some ⟨here x,m,(radius_pos x).le,h⟩)
  exact aux x _ n i fun j => le_of_lt (r j)

/-- Successful output patch, with both inputs funded at energy bound b
and also by f,g respectively when in the appropriate sectors. -/
def Patch (b : ℝ) (s t : Set Angle) (f g q : Image) :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
    (C : Plan I J), Funded b s f C.f ∧ Funded b t g C.g ∧ q = C.h

lemma rich (hs : Sector i s) (ht : Sector i t)
    (eok : Budget s f e) (dok : Budget t g d)
    (cover : Cover i s t h e d) (energy : EnergyLE h b) :
    ∀ᵐ z ∂rays, z.1 ∈ face i → ∀ a, 0 ≤ a → a < h z →
      ∃ q, Patch b s t f g q ∧ a < q z := by
  filter_upwards [cover,energy] with z c k hz a n ah
  obtain ⟨m,am,mh⟩ := exists_between ah
  have r := radius_pos z
  have mh := mul_lt_mul_of_pos_left mh r
  have fundable : Fundable s t e d z (radius z * m) :=
    fun x hx y hy => fund (hs.subset hx.1) (ht.subset hy.1) hz fun ew en =>
      mh.trans_le (c hz _ hx.1 _ hy.1 _ _ hx.2 hy.2 ew en)
  have mb := mh.trans_le k
  have hb := (mul_pos r (n.trans_lt am)).trans mb
  obtain ⟨δ,pos,u⟩ := exists_between (div_pos (sub_pos.mpr mb) (show 0 < radius z + 1 by linarith))
  have u := (lt_div_iff₀' (by linarith)).mp u
  obtain ⟨_,v,w⟩ := pool hs ht eok dok fundable hb.le pos (by linarith) (b/δ)
  obtain ⟨I,J,_,_,_,_,cells,zwin,x,y⟩ := table
    (fun p x => Pay b δ e p.slope p.a x) (fun p y => Pay b δ d p.slope p.b y) (Win z _) v w
  let C : Plan I J := ⟨cells,
    zero_row hs.nonempty eok (div_pos hb pos) x,
    zero_row ht.nonempty dok (div_pos hb pos) y⟩
  refine ⟨C.h,⟨I,J,_,_,_,_,C, funded hb pos eok _ _ x C.tent_f,
    funded hb pos dok _ _ y C.tent_g,rfl⟩,am.trans_le ((le_canopy _ _ _).mpr ?_)⟩
  rintro ⟨i,j⟩
  refine le_max_of_le_left ((mul_le_mul_iff_right₀ r).mp ?_)
  have p := zwin i j
  rw [Win,money] at p
  exact p.le

end Grid
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
