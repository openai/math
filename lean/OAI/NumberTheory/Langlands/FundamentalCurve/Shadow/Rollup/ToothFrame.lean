module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Tooth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.FrameScreen
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Applying the packing switch in a pool ring

Transfer of fuse and carry to the ring, using frame stability.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup

open CategoryTheory.Langlands
open scoped Ac Classical

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P}

variable (F : W.Frame d)

/-- Map of operators on one word to operators on another, by clean amplification. -/
def Gain (f : d.R → d.R) (x y : P.Word) : Prop :=
  ∃ (U : W.C) (i : IsoA (x.obj ⊗ₒ U) y.obj), 0 < W.size U ∧ W.score.Clear i.hom ∧
    ∀ a, f (F.put x a) = F.put y (i.inv ≫ₐ a ▷ₐ U ≫ₐ i.hom)

variable {F} {f g : d.R → d.R} {z x y : P.Word}

theorem Gain.adjust (h : Gain F f x y) (e : ∀ a, g (F.put x a) = f (F.put x a)) :
    Gain F g x y :=
  let ⟨_,_,p,q,i⟩ := h
  ⟨_,_,p,q,fun a => (e a).trans (i a)⟩

theorem Gain.supp (h : Gain F f x y) (m : F.Sound) {a} (ha : a ∈ d.onWord x.rows) :
    f a ∈ d.onWord y.rows := by
  obtain ⟨_,rfl⟩ := m.exists_put x ha
  obtain ⟨_,_,-,-,i⟩ := h
  rw [i]
  exact m.mem y _

section
variable [W.Laws]

theorem Gain.extend (m : F.Sound) (h : x.rows ⊆ y.rows) : Gain F id x y :=
  m.extend x y h

theorem Gain.move (m : F.Sound) (x) (p) : Gain F (d.move p) x (x.move p) :=
  let ⟨_,_,p,q,i⟩ := m.extend (x.move p) (x.move p) (by exact fun _ => id)
  ⟨_,_,p,q,fun a => (m.move _ _ _).trans (i a)⟩

theorem Gain.trans (h : Gain F f x y) (h' : Gain F g y z) :
    Gain F (g ∘ f) x z := by
  obtain ⟨U,i,p,q,e⟩ := h
  obtain ⟨V,j,r,s,e'⟩ := h'
  refine ⟨U ⊗ₒ V, (tAssoc _ _ _).symm.trans ((i.tensor (.refl _)).trans j),
    ?_, ?_, ?_⟩
  · simpa using mul_pos p r
  · exact (W.clear_inv (W.clear_tAssoc ..)).seq ((q.tensor (W.clear_aid _)).seq s)
  intro a
  rw [Function.comp_apply,e,e']
  congr 1
  change _ = ((j.inv ≫ₐ i.inv ▷ₐ V) ≫ₐ (tAssoc ..).hom) ≫ₐ _ ≫ₐ
    (tAssoc ..).inv ≫ₐ i.hom ▷ₐ V ≫ₐ j.hom
  simp only [wr_seq, Mor.seq_assoc]
  rw [← raₐ% tAssoc_nat₁, raₐ% IsoA.hom_inv]


theorem Gain.outer (h : Gain F f x y) (m : F.Sound) {x' y' : P.Word}
    (hx : x'.rows ⊆ x.rows) (hy : y.rows ⊆ y'.rows) : Gain F f x' y' :=
  ((Gain.extend m hx).trans h).trans (Gain.extend m hy)

namespace Tooth

variable {Z X : W.C} (t : Tooth Z X)

theorem positive (pos : 0 < W.size Z) : 0 < W.size t.Y := by
  rw [← W.size_iso t.e, W.size_tensor] at pos
  exact (W.size_nonneg _).lt_of_ne (by rintro h; rw [← h, zero_mul] at pos; exact pos.false)

theorem clear_flip (c : W.score.Clear t.e.hom) : W.score.Clear t.flip :=
  ((W.clear_inv c).tensor (W.clear_aid X)).seq
    ((((W.clear_tBraid ..).tensor (W.clear_aid X)).seq
      ((W.clear_tAssoc ..).seq (W.clear_tBraid ..))).seq
        (c.tensor (W.clear_aid X)))

theorem clear_gain (c : W.score.Clear t.e.hom) (U) : W.score.Clear (t.gain U).hom :=
  (W.clear_tBraid ..).seq ((W.clear_inv (W.clear_tAssoc ..)).seq (c.tensor (W.clear_aid U)))

end Tooth
end

namespace Tooth
variable (F z x)

/-- Implementing involution. -/
def switch (h : Disjoint z.rows x.rows) (t : Tooth z.obj x.obj) : d.R :=
  F.put (z.pair x h) t.flip

variable {F z x}

theorem switch_mul_self (m : F.Sound) (h) (t : Tooth z.obj x.obj) :
    t.switch F z x h * t.switch F z x h = 1 := by
  unfold switch
  rw [← m.seq, twice]
  exact m.aid _


private theorem put_reorder (s : F.screen.Stable)
    {e : IsoA x.obj y.obj} (he : Screen.Reorder (label := fun u : W.Live => u.val) x y e)
    (a : Mor y.obj y.obj) :
    F.put x (e.hom ≫ₐ a ≫ₐ e.inv) = F.put y a :=
  s.reorder he.symm a

private theorem put_assoc (s : F.screen.Stable) (z x y : P.Word)
    (h k l n) (a) :
    F.put ((z.pair x h).pair y k)
        ((tAssoc z.obj x.obj y.obj).hom ≫ₐ a ≫ₐ (tAssoc _ _ _).inv) =
      F.put (z.pair (x.pair y l) n) a :=
  put_reorder s (.assoc ..) a

private theorem put_right (m : F.Sound) (x y : P.Word) (h)
    (a : Mor x.obj x.obj) :
    F.put (x.pair y h) (a ▷ₐ y.obj) = F.put x a := by
  rw [m.pair,m.aid,mul_one]

private theorem put_swap (m : F.Sound) (s : F.screen.Stable) (z x y : P.Word)
    (h k l) (a : Mor (z.obj ⊗ₒ y.obj) (z.obj ⊗ₒ y.obj)) :
    F.put ((z.pair x h).pair y k)
        ((tSwapRight z.obj x.obj y.obj).hom ≫ₐ a ▷ₐ x.obj ≫ₐ (tSwapRight _ _ _).inv) =
      F.put (z.pair y l) a := by
  have xy : Disjoint x.rows y.rows :=
    (Finset.disjoint_union_left.mp (by simpa using k :
      Disjoint (z.rows ∪ x.rows) y.rows)).2
  have g : Disjoint (z.pair y l).rows x.rows := by simp [h,xy.symm]
  rw [← put_right m (z.pair y l) x g]
  have k' : Disjoint (x.pair z h.symm).rows y.rows := by simp [xy,l]
  exact put_reorder s
    (.trans (.pair k k' (.braid ..) (.refl _)) (.trans (.assoc _ _ _ _ _ _ g.symm) (.braid ..))) _

theorem Fuse.mul (m : F.Sound) (s : F.screen.Stable)
    (z x y : P.Word) (a b c p)
    {t : Tooth z.obj x.obj} {u : Tooth z.obj y.obj}
    {v : Tooth z.obj (x.obj ⊗ₒ y.obj)} (h : t.Fuse u v) :
    v.switch F z (x.pair y c) p = t.switch F z x a * u.switch F z y b := by
  have k : Disjoint (z.pair x a).rows y.rows := by simp [b,c]
  unfold switch
  rw [← put_assoc s _ _ _ a k, h, m.seq, put_right m, put_swap m s _ _ _ _ _ b]

theorem gain_switch [W.Laws] (m : F.Sound) (s : F.screen.Stable)
    (z x y : P.Word) (a b c)
    (t : Tooth z.obj x.obj) (ht : W.score.Clear t.e.hom) :
    Gain F (fun r => t.switch F z x a * r * t.switch F z x a) (x.pair y c) (z.pair y b) := by
  refine ⟨_,t.gain _, t.positive (Wires.word_pos z), t.clear_gain ht _, fun r => ?_⟩
  have k : Disjoint (z.pair x a).rows y.rows := by simp [b,c]
  have p : Disjoint z.rows (x.pair y c).rows := by simp [a,b]
  have h := congrArg (F.put ((z.pair x a).pair y k)) (t.carry (U := y.obj) r)
  rw [m.seq, put_assoc s _ _ _ _ _ c p, m.pair z, m.aid, one_mul,
      m.seq, put_right m, put_swap m s _ _ _ _ _ b] at h
  change t.switch F z x a * _ = _ * t.switch F z x a at h
  dsimp only
  rw [h, mul_assoc, switch_mul_self m, mul_one]
  rfl

