module
public import OAI.NumberTheory.RankCircuits.Carillon.Sound
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

private theorem split_max (s : IPred Marker) (f : Col ⟶ᵢ ℝˢ) (a b : ℝˢ) :
    ∃ d : ℝˢ, htotal f ≤ hcard (ISub s) * a + ((hcard Col:ℝˢ) - hcard (ISub s)) * b +
      hcard Col * d ∧
      ((∃ i, i ∈ s ∧ d = f (markCol i) - a) ∨
      ∃ j, (∀ i, i ∈ s → j ≠ markCol i) ∧ d = f j - b) := by
  have i0 : Nonempty Col := ⟨markCol (wick 0)⟩
  standardize with i0
  classical
  let h := Sum.elim (fun i => if s i then a-b else 0) (fun (_ : capture.Bit) => (0:ℝ))
  have hs : ∑ j : capture.Col, h j = Nat.card (Subtype s) * (a-b) := by
    rw [Fintype.sum_sum_type]
    simp [h, ← Finset.sum_filter, Fintype.card_subtype,mul_sub]
  let e (j) := f j - (h j + b)
  obtain ⟨j,_,m⟩ := Finset.exists_max_image _ e Finset.univ_nonempty
  refine ⟨e j, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, (e j + (h i + b)) := Finset.sum_le_sum (fun i p => sub_le_iff_le_add.mp (m i p))
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hs,Finset.sum_const,Finset.sum_const]
        simp only [Nat.card_eq_fintype_card,Finset.card_univ,nsmul_eq_mul]
        ring
  cases j with
  | inl i =>
    by_cases k : s i
    · exact Or.inl ⟨i,k, by simp [e,h,k]⟩
    · exact Or.inr ⟨.inl i,fun _ z he => k ((Sum.inl.inj he) ▸ z), by simp [e,h,k]⟩
  | inr i => exact Or.inr ⟨.inr i,by simp,by simp [e,h]⟩

theorem chime_split_bound (s : IPred Marker) (f : Col → topS.R) (l : Legal f)
    (a b : ℝˢ) (h : ∀ i, i ∈ s → (f (markCol i)).val ≤ₐ[gS.v] a)
    (k : ∀ j, (∀ i, i ∈ s → j ≠ markCol i) → (f j).val ≤ₐ[gS.v] b) :
    (Scale.sum f).val ≤ₐ[gS.v]
      hcard (ISub s) * a + ((hcard Col:ℝˢ) - hcard (ISub s)) * b := by
  obtain ⟨g,e⟩ := l.approxRes
  have sum : htotal g =ₐ[topS.v] (Scale.sum f).val := by
    rw [show htotal g = hsum g from ?_]
    · exact Scale.sum_approx (g:=g) (f:=f) (by legal) e
    standardize; rw [FMeasure.eval_count]; congr; exact Subsingleton.elim ..
  obtain ⟨d,le,r⟩ := split_max s g a b
  have hd : d ≤ₐ[gS.v] 0 := by
    rcases r with ⟨i,p,rfl⟩ | ⟨j,p,rfl⟩
    · trop only [h i p,e (markCol i)]
    trop only [k j p,e j]
  xtrop only [sum,le,hd,col_card_bound]

variable {D : Instrument E V} {r : Row} {t : ℝˢ} {X Y : V.Pt}

def coax (D : Instrument E V) (r : Row) (t : ℝˢ) (Y : V.Pt) (i : Col) :=
  D.pitchAt r t (hsingle i 1) Y

@[scoped trop_trigger coax] theorem coax_nonneg (D : Instrument E V) (r t Y i) :
    0 ≤ D.coax r t Y i :=
  pitchAt_nonneg ..

namespace TraceTune

theorem upper (h : D.TraceTune r t Y) (s : IPred Marker) (a b : ℝˢ)
    (ha : ∀ i, i ∈ s → D.coax r t Y (markCol i) ≤ₐ[gS.v] a)
    (hb : ∀ j, (∀ i, i ∈ s → j ≠ markCol i) → D.coax r t Y j ≤ₐ[gS.v] b) :
    m * D.rateAt r t Y ≤ₐ[gS.v]
      hcard (ISub s) * a + ((hcard Col:ℝˢ) - hcard (ISub s)) * b := by
  unfold TraceTune at h
  trop only [h,chime_split_bound s (D.chime r t Y) (by legal) a b ha hb]

theorem lower (h : D.TraceTune r t Y) (s : IPred Marker) (a : ℝˢ)
    (ha : ∀ i, i ∈ s → a ≤ₐ[gS.v] D.coax r t Y (markCol i)) :
    hcard (ISub s) * a ≤ₐ[gS.v] m * D.rateAt r t Y := by
  have w := chime_split_bound s (fun i => 0 - D.chime r t Y i) (by legal) (-a) 0
    (fun i e => by
      rw [Scale.R.val_sub, Scale.R.val_zero, zero_sub]
      change -D.coax _ _ _ _ ≤ₐ[gS.v] _
      trop only [ha i e])
    (fun j _ => by
      rw [Scale.R.val_sub, Scale.R.val_zero, zero_sub]
      change -D.coax _ _ _ _ ≤ₐ[gS.v] _; trop)
  rw [Scale.sum_sub (f:=fun _ => 0) (g:=D.chime r t Y) (by legal) (by legal),
    Scale.sum_const (G:=topS) (I:=Col) (c:=0),mul_zero,
    Scale.R.val_sub,Scale.R.val_zero,mul_neg,mul_zero] at w
  unfold TraceTune at h; trop only [h,w]

theorem single (h : D.TraceTune r t Y) (i) :
    D.coax r t Y i ≤ₐ[gS.v] m * D.rateAt r t Y := by
  have b : D.coax r t Y i ≤ (Scale.sum (D.chime r t Y)).val :=
    Scale.single_le_sum (f:=D.chime r t Y) (by legal) (fun _ => Loss.nonneg ..) i
  unfold TraceTune at h; trop

theorem sub_sparse (h : D.TraceTune r t Y) (g : D.TraceTune r t X) (s : IPred Marker) (a)
    (ha : ∀ i, i ∈ s → D.coax r t Y (markCol i) ≤ₐ[gS.v] a)
    (hb : ∀ j, (∀ i, i ∈ s → j ≠ markCol i) →
      D.coax r t Y j ≤ₐ[gS.v] D.coax r t X j) :
    m * D.rateAt r t Y - m * D.rateAt r t X ≤ₐ[gS.v] hcard (ISub s) * a := by
  have w := chime_split_bound s (fun i => D.chime r t Y i - D.chime r t X i) (by legal) a 0
    (fun i e => by
      rw [Scale.R.val_sub]; change D.coax _ _ _ _ - D.coax _ _ _ _ ≤ₐ[gS.v] _
      trop only [ha i e])
    (fun j e => by
      rw [Scale.R.val_sub]; change D.coax _ _ _ _ - D.coax _ _ _ _ ≤ₐ[gS.v] _
      trop only [hb j e])
  rw [Scale.sum_sub (f:=D.chime r t Y) (g:=D.chime r t X) (by legal) (by legal),
    Scale.R.val_sub,mul_zero] at w
  unfold TraceTune at *
  trop only [h,g,w]

theorem drop_single (h : D.TraceTune r t Y) (g : D.TraceTune r t X)
    (k : ∀ i, D.coax r t Y i ≤ D.coax r t X i) (i) :
    D.coax r t X i - D.coax r t Y i ≤ₐ[gS.v]
      m * D.rateAt r t X - m * D.rateAt r t Y := by
  have b := Scale.single_le_sum
    (f:=fun j => D.chime r t X j - D.chime r t Y j) (by legal)
    (fun j => sub_nonneg_of_le (show D.chime r t Y j ≤ D.chime r t X j from k j)) i
  rw [Scale.sum_sub (f:=D.chime r t X) (g:=D.chime r t Y) (by legal) (by legal)] at b
  have e :
      D.coax r t X i - D.coax r t Y i ≤
        (Scale.sum (D.chime r t X)).val - (Scale.sum (D.chime r t Y)).val := by
    simpa only [Scale.R.val_sub] using! (show (_:topS.R).val ≤ (_:topS.R).val from b)
  unfold TraceTune at h g; trop only [h,g,e]

end TraceTune
end Harp.Instrument
end OAI.NumberTheory.RankCircuits
