module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound.Mix.MixPic

/-!
# Stacking years
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Filter
open scoped Topology

universe u

variable {I : Type u} {U : UFrame I} {J : Type} (V : UFrame J)

def Viewport.outer (v : Viewport U) : Viewport (V.prod U) where
  width ji := v.width ji.2
  W ji := v.W ji.2
  width_pos _ := v.width_pos _
  W_pos _ := v.W_pos _
  wide t := (Eventually.of_forall (f := V.f) fun _ => v.wide t :
    ∀ᶠ _ in V.f, ∀ᶠ i in U.f, v.width i * t ≤ v.W i)

namespace Aerial

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  (X Y Z : Aerial C) (v : Viewport U)

def reindex {K : Type*} (f : K → I) : Aerial (fun k => C (f k)) where
  bundle k := X.bundle (f k)
  unit k := X.unit (f k)
  unit_pos k := X.unit_pos (f k)

abbrev outer (_ : UFrame J) := X.reindex (Prod.snd : J × I → I)

abbrev mix : Sound.Mix (Fuses.prod V U) (fun _ => X.sound v)
    ((X.outer V).sound (v.outer V)) where
  stride _ := 1
  stride_pos _ := zero_lt_one
  par _ := 1
  par_pos _ := zero_lt_one
  width _ := (mul_one _).symm
  scale _ := (mul_one _).symm

variable [∀ i, Measured (C i)]

/-- A bounded stack of pictures. -/
structure Album [Serre.Available.{u}] where
  page : J → X.Pic v
  bound : ∃ M, ∀ᶠ j in V.f, rk (page j) ≤ M

namespace Album

variable [Serre.Available.{u}] {V X v} (x y : Album V X v)

def cover : (X.outer V).Pic (v.outer V) :=
  (X.mix V v).portrait (X := fun _ => X.bus v) x.page

lemma paints : (X.mix V v).Paints (X := fun _ => X.bus v) x.page x.cover := by
  obtain ⟨M, hm⟩ := x.bound
  exact Sound.Mix.paints_portrait _ _ ((X.mix V v).paintable (X := fun _ => X.bus v)
    x.page (M := M)
    (hm.mono fun _ h => (div_one _).trans_le h))

lemma gap : Tendsto (fun j => Langlands.gap (x.page j) (y.page j)) V.f
    (𝓝 (Langlands.gap x.cover y.cover)) :=
  (x.paints.gap y.paints).congr fun _ => div_one _

lemma le_iff : x.cover ≤ y.cover ↔
    Tendsto (fun j => Langlands.gap (x.page j) (y.page j)) V.f (𝓝 0) := by
  constructor
  · intro h
    rw [← show Langlands.gap x.cover y.cover = 0 from
      le_antisymm (gap_nonpos.mpr h) (gap_nonneg ..)]
    exact x.gap y
  · intro h
    exact gap_nonpos.mp (tendsto_nhds_unique (x.gap y) h).le

lemma shows (raw : ∀ _ : J, ∀ i, Sb (X.bus v i))
    (h : ∀ᶠ j in V.f, (X.sound v).Shows (raw j) (x.page j)) :
    ((X.outer V).sound (v.outer V)).Shows (fun ji => raw ji.1 ji.2) x.cover :=
  x.paints.shows raw h

end Album

namespace Sends

open CategoryTheory.Langlands

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z} (s : Sends X Y Z)

def outer : Sends (X.outer V) (Y.outer V) (Z.outer V) where
  send ji := s.send ji.2

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [Serre.Available.{u}] {V v}

lemma sees_cover (x : X.Album V v) (y : Y.Album V v) (z : Z.Album V v)
    (hr : ∀ᶠ j in V.f, (s.split v).Sees (x.page j) (y.page j) (z.page j)) :
    ((s.outer V).split (v.outer V)).Sees x.cover y.cover z.cover := by
  let P j := (s.split v).Sees (x.page j) (y.page j) (z.page j)
  have lifts := fun (j) (hj : P j) => (X.sound v).test_lift (Y.sound v) (Z.sound v) (s.raw v)
    (x := (x.page j).val) (y := (y.page j).val) (z := (z.page j).val) hj
  choose! a b c ha hb hc hf using lifts
  change ∀ᶠ j in V.f, P j at hr
  unfold SnapSplit.Sees
  rw [← (x.shows a (hr.mono ha)).val, ← (y.shows b (hr.mono hb)).val, ← (z.shows c (hr.mono hc)).val]
  refine ((X.outer V).sound (v.outer V)).test_sub _ _ ((s.outer V).raw (v.outer V)) ?_
  exact (show ∀ᶠ j in V.f, ∀ᶠ i in U.f, (s.raw v i).rel (a j i) (b j i) (c j i) from
    hr.mono fun j hj => Eventually.of_forall (hf j hj))

end Sends
end Aerial

end OAI.NumberTheory.Langlands.LatticeModifications
