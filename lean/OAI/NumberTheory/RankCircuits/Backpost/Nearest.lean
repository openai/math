/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Solo
public import OAI.NumberTheory.RankCircuits.Flags.Envelope

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Embeds

open NSA Dynamo
set_option synthInstance.maxSize 4096
variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj}
  {f : V.Pt → W.Pt}

/-- Indicator tariff of the range. -/
@[expose] def rangeTariff (h : Embeds f) : Tariff W where
  rate y c := y ∈ Set.range f ∧ c = 0
  nonneg e := e.2.ge
  zero := ⟨⟨0,h.zero⟩,rfl⟩
  shift := by
    rintro _ _ ⟨⟨x,rfl⟩,rfl⟩ a
    exact ⟨⟨_,h.shift x a⟩,rfl⟩
  seg := by
    rintro _ _ _ _ ⟨⟨x,rfl⟩,rfl⟩ ⟨⟨y,rfl⟩,rfl⟩ t _ _
    exact ⟨0,⟨⟨_,h.seg x y t⟩,rfl⟩,by simp⟩
  sort := by
    rintro _ _ _ _ ⟨⟨x,rfl⟩,rfl⟩ ⟨⟨y,rfl⟩,rfl⟩
    exact ⟨0,0,⟨⟨_,h.inf x y⟩,rfl⟩,⟨⟨_,h.sup x y⟩,rfl⟩,le_rfl⟩

variable [A.BoxCompact]

structure Regular (f : V.Pt → W.Pt) : Prop where
  legal : Legal f
  rich (I : NSA.Obj.{3}) (x : I → V.Pt) : Richly x → Richly (fun i => f (x i))

private theorem nearest_family {I : NSA.Obj} [Testable I]
    (h : Embeds f) (hf : Regular f) (y : I → W.Pt) (ly : Legal y) :
    ∃ x : I → V.Pt, Legal x ∧
      ∀ i, h.rangeTariff.Best .unary (fun _ => y i) (f (x i)) 0 := by
  obtain ⟨a,p,b⟩ := Pt.bounded (by legal) ly
  obtain ⟨x,l,k⟩ := (stocked_box (fun _ : I => V) (fun _ => a) (by legal) (by legal) (fun _ => p)).min
    (fun i z => (f z).d (y i)^2) (by rich [hf.rich])
  refine ⟨fun i => x i,by legal,fun i => ⟨⟨⟨_,rfl⟩,rfl⟩,?_⟩⟩
  rintro _ _ ⟨⟨z,rfl⟩,rfl⟩
  rw [fid_diag,fid_diag]
  have le : (f (x i)).d (y i)^2 ≤ (f (z.clip a)).d (y i)^2 :=
    k i ⟨_,z.clip_box p⟩
  rw [h.clip] at le
  have le' := (f z).d_clip (y i) a
  rw [(b i).clip] at le'
  cash

variable (h : Embeds f) (hf : Regular f)

include hf in
theorem exists_nearest (y : W.Pt) :
    ∃ x, h.rangeTariff.Best .unary (fun _ => y) (f x) 0 :=
  let ⟨_,_,k⟩ := nearest_family h hf (fun _ : Solo => y) (by legal)
  ⟨_,k solo⟩

/-- Closest point in an embedded sub-arena. -/
def nearest (h : Embeds f) (hf : Regular f) (y : W.Pt) : V.Pt :=
  (h.exists_nearest hf y).choose

theorem nearest_best (y : W.Pt) :
    h.rangeTariff.Best .unary (fun _ => y) (f (h.nearest hf y)) 0 :=
  (h.exists_nearest hf y).choose_spec

theorem legal_nearest : Legal (h.nearest hf) := by
  legal_intro I y ly
  obtain ⟨x,l,k⟩ := nearest_family h hf y (by legal)
  rw [show (fun i => h.nearest hf (y i)) = x from funext (fun i =>
    h.injective ((h.nearest_best hf (y i)).unique (k i)).1)]
  legal

theorem nearest_gap (y : W.Pt) (x : V.Pt) :
    (h.nearest hf y).d x ^ 2 + (f (h.nearest hf y)).d y ^ 2 ≤ y.d (f x) ^ 2 := by
  have g := (h.nearest_best hf y).gap ⟨⟨x,rfl⟩,rfl⟩
  rw [fid_diag,fid_diag,h.d] at g
  rw [y.d_comm]
  cash

theorem nearest_eq (y : W.Pt) (x : V.Pt)
    (p : (f x).d y ≤ (f (h.nearest hf y)).d y) :
    h.nearest hf y = x := by
  rw [← Pt.d_eq_zero]
  cash [h.nearest_gap hf y x,y.d_comm (f x)]

@[simp] theorem nearest_embed (x : V.Pt) : h.nearest hf (f x) = x :=
  h.nearest_eq hf _ _ (by rw [Pt.d_self]; cash)

theorem nearest_map (s : V.Aut) (t : W.Aut)
    (e : ∀ x, f (s x) = t (f x)) (y : W.Pt) :
    h.nearest hf (t y) = s (h.nearest hf y) := by
  apply h.nearest_eq
  obtain ⟨x,hx⟩ := s.bijective.2 (h.nearest hf (t y))
  rw [← hx,e,e,t.d,t.d]
  cash [h.nearest_gap hf y x,y.d_comm (f x)]

/-- Envelope on the ambient object with closest-point operator. -/
@[expose] def rangeEnvelope (h : Embeds f) (hf : Regular f) : Envelope W where
  P x := f (h.nearest hf x)
  rent _ := 0
  lp := legal_fun fun _ _ hx => hf.legal.map ((legal_nearest h hf).map hx)
  lr := by legal
  rep := ⟨_,h.nearest_best hf⟩
  penalty I x hx := by
    obtain ⟨a,p,b⟩ := Pt.bounded_large (by legal) hx.legal
    refine (minted_box_petit (fun _ : I => V) (fun _ => a) (by rich) (by rich) (fun _ => p)).stocked.penalty
      (fun i z => 0 + (f z).d (x i)^2/2) ?_ ?_ (by rich [hf.rich])
    · intro i z; cash [h.nearest_gap hf (x i) z, (x i).d_comm (f z)]
    · intro i
      refine ⟨⟨h.nearest hf (x i),?_⟩,rfl⟩
      have e : h.nearest hf (x i) = (h.nearest hf (x i)).clip a := by
        apply nearest_eq
        rw [h.clip]
        simpa only [(b i).clip] using (f (h.nearest hf (x i))).d_clip (x i) a
      rw [e]; exact Pt.clip_box _ p

theorem nearest_d (x y : W.Pt) :
    (h.nearest hf x).d (h.nearest hf y) ≤ x.d y := by
  rw [← h.d]
  exact (h.rangeEnvelope hf).d x y

theorem nearest_tail (x y : W.Pt) (a) :
    (h.nearest hf x).tail (h.nearest hf y) a ≤ x.tail y a := by
  rw [← h.tail]
  exact (h.rangeEnvelope hf).tail x y a

theorem nearest_owe (x y : W.Pt) (a) :
    (h.nearest hf x).owe (h.nearest hf y) a ≤ x.owe y a := by
  rw [← h.owe]
  exact (h.rangeEnvelope hf).owe x y a

theorem nearest_box {x : W.Pt} {a} (b : x.box a) : (h.nearest hf x).box a := by
  rw [← h.box]
  exact (h.rangeEnvelope hf).box b

end OAI.NumberTheory.RankCircuits.Arena.Embeds
