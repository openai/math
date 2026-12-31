module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill

/-!
# Descending the high mesh to the layout field
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill

open Real GField Restr Incidence

variable (d : Drill)

open Classical in
/-- High mesh seen at layout resolution K₁. -/
def high : Meshed d.K₁.G d.ι where
  I := d.Q.I
  S := d.Q.S.image d.lab
  cell := d.Q.cell

theorem mem_high {g} :
    g ∈ d.high.S ↔ ∃ x ∈ d.Q.S, d.lab x = g := by
  classical
  exact Finset.mem_image

def proj (i : d.Q.Vert) : d.high.Vert :=
  ⟨i.1, d.lab (d.Q.label i), d.mem_high.mpr ⟨_, i.2.2, rfl⟩⟩

theorem proj_surjective : Function.Surjective d.proj := by
  rintro ⟨j, g, hg⟩
  obtain ⟨x, hx, rfl⟩ := d.mem_high.mp hg
  exact ⟨⟨j, x, hx⟩, rfl⟩

theorem groups_factor {κ : Type} {tag}
    (hp : Groups d.h d.Q (κ := κ) tag) :
    ∃ q, tag = q ∘ d.proj := by
  let r i := (d.proj_surjective i).choose
  refine ⟨tag ∘ r, funext fun i => ?_⟩
  have e : d.proj i = d.proj (r (d.proj i)) :=
    (d.proj_surjective _).choose_spec.symm
  exact hp _ _ (congrArg (fun i : d.high.Vert => i.1) e) (congrArg d.high.label e)

variable {d} (hd : d.Valid)

namespace Valid

include hd

theorem high_lifts : lifts d.h d.high.S = d.Q.S := by
  ext g
  rw [mem_lifts, d.mem_high]
  exact ⟨fun ⟨x, hx, he⟩ => (hd.sat x g he).mp hx, fun hg => ⟨_, hg, rfl⟩⟩

theorem high_good : d.high.Good :=
  ⟨⟨hd.good.pos, (lifts_nonempty d.h _).mp (by rw [hd.high_lifts]; exact hd.good.labels)⟩,
    hd.good.partition⟩

theorem high_density : d.high.density = d.Q.density := by
  rw [Side.density, Side.density, card_G, card_G,
    div_eq_div_iff (Nat.cast_ne_zero.mpr d.K₁.d_pos.ne') (Nat.cast_ne_zero.mpr d.K.d_pos.ne')]
  have h := card_lifts d.h d.high.S
  rw [hd.high_lifts] at h
  exact_mod_cast h.symm

theorem high_ord : d.high.highOrd d.H = d.Q.highOrd d.H := by
  rw [Side.highOrd, Side.horiz, hd.high_density]
  rfl

theorem high_fits : Fits d.T d.H d.M d.high :=
  ⟨hd.fits.lo, hd.fits.hi,
    hd.fits.ord_min.trans_eq hd.high_ord.symm,
    hd.high_ord.trans_le hd.fits.ord_max,
    by rw [hd.high_ord]; exact hd.fits.deep,
    hd.fits.fine, hd.fits.count⟩

theorem high_scale : d.R.High d.high.toSide :=
  hd.high_fits.high hd.size hd.T1 hd.high_good

variable (g : d.K₀.G)

theorem low_scale : d.R.Low (d.low g).toSide :=
  hd.size.low d.h₀ g (by linarith only [hd.T16]) hd.low_T

theorem low_regular : RegularSet d.K₁ d.T (d.low g).S := by
  refine ⟨d.K₀, d.h₀, le_trans ?_ hd.low_T, fun x y he => ?_⟩
  · rw [lowOrder, le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num)))]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [exp_sixteenth])
  · simp [low, basin, he]

theorem strong : d.R.Strong (d.low g).toSide d.high.toSide :=
  hd.high_fits.strong d.h₀ g hd.size hd.T1

end Valid

variable (d)

def lowEquiv (g) : (d.low g).Vert ≃ Label d.h₀ g where
  toFun i := ⟨(d.low g).label i, Finset.mem_singleton.mp (mem_lifts.mp i.2.2)⟩
  invFun a := ⟨(), a.val, mem_lifts.mpr (Finset.mem_singleton.mpr a.prop)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill
