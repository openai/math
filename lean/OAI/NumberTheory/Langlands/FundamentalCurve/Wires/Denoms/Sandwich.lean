module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Sends

/-!
# The square dividing gate from the sandwich
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {D : W.Denoms} {X Y Z T : W.C} {U F : Pattern G.Z} {f : G.Z → Mor X Y}


@[expose] public section

structure Rings (D : W.Denoms) (F : Pattern G.Z) (f : G.Z → Mor X Y) : Prop where
  sends : D.Sends f
  tests : G.Tests W.score.nu F (extPose f)

structure Blade (D : W.Denoms) (U : Pattern G.Z) (f : G.Z → Mor X Y) : Prop where
  sends : D.Sends f
  has : D.Has U (extPose f)

structure Cleaver (D : W.Denoms) (U : Pattern G.Z) (d : G.Z → Mor X X) : Prop where
  sends : D.Sends d
  shield : W.Shield U (extPose d)
  trim : D.Trims U (extPose d)

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [W.AmpPack]
variable {g : G.Z → Mor Y Z} {d : G.Z → Mor X X}

lemma Admits.rings {a} (h : D.Admits a) (t : G.Tests W.score.nu F a)
    (e : ∀ x, a x 1 = f x) : D.Rings F f :=
  ⟨⟨_,h,e⟩, by rwa [h.ext e]⟩

lemma Sends.ext_seq (h : D.Sends f) (k : D.Sends g) :
    extPose (fun x => f x ≫ₐ g x) = fun x y => extPose f x y ≫ₐ extPose g x y :=
  (h.admits.seq k.admits).ext fun _ => by rw [h.ext_one,k.ext_one]

lemma Sends.ext_wr (h : D.Sends f) (Z) :
    extPose (fun x => f x ▷ₐ Z) = fun x y => extPose f x y ▷ₐ Z :=
  (h.admits.wr _).ext fun _ => by rw [h.ext_one]


lemma Sends.ext_wl (h : D.Sends f) (Z) :
    extPose (fun x => Z ◁ₐ f x) = fun x y => Z ◁ₐ extPose f x y :=
  (h.admits.wl _).ext fun _ => by rw [h.ext_one]

lemma Sends.rings_zero (h : D.Sends f) : D.Rings 0 f :=
  ⟨h, fun x y => (h.admits.strict x y).testsAt⟩

lemma Rings.post (h : D.Rings F f) (k : D.Sends g) :
    D.Rings F (fun x => f x ≫ₐ g x) :=
  ⟨h.sends.seq k, by
    rw [h.sends.ext_seq k]
    exact fun x y => W.seq.testsAt_left
      (h.sends.admits.strict x y).rat (k.admits.strict x y) (h.tests x y)⟩

lemma Sends.pre (h : D.Sends f) (k : D.Rings F g) :
    D.Rings F (fun x => f x ≫ₐ g x) :=
  ⟨h.seq k.sends, by
    rw [h.ext_seq k.sends]
    exact fun x y => W.seq.swap.testsAt_left
      (k.sends.admits.strict x y).rat (h.admits.strict x y) (k.tests x y)⟩

lemma Rings.wr (h : D.Rings F f) (Z) :
    D.Rings F (fun x => f x ▷ₐ Z) := by
  refine ⟨h.sends.wr _, ?_⟩
  rw [h.sends.ext_wr]
  intro x y
  exact
    ⟨fun p => by simp [(h.tests x y).zero p],
      fun p => le_trans ((h.tests x y).depth p)
        ((le_add_of_nonneg_right ((W.clear_aid Z).strict.ok _)).trans
          (W.depth_tensor _ (h.sends.admits.strict x y).rat (W.clear_aid Z).rat))⟩


lemma Rings.wl (h : D.Rings F f) (Z) :
    D.Rings F (fun x => Z ◁ₐ f x) := by
  refine ⟨h.sends.wl _, ?_⟩
  rw [h.sends.ext_wl]
  intro x y
  exact
    ⟨fun p => by simp [(h.tests x y).zero p],
      fun p => le_trans ((h.tests x y).depth p)
        ((le_add_of_nonneg_left ((W.clear_aid Z).strict.ok _)).trans
          (W.depth_tensor _ (W.clear_aid Z).rat (h.sends.admits.strict x y).rat))⟩

lemma blade {a} (h : D.Has U a)
    (e : ∀ x, a x 1 = f x) : D.Blade U f :=
  have b : D.Admits a := h.binary _
  ⟨⟨_,b,e⟩, by rwa [b.ext e]⟩

lemma Blade.wr (h : D.Blade U f) {Z} (hz : 0 < W.size Z) :
    D.Blade U (fun x => f x ▷ₐ Z) :=
  ⟨h.sends.wr _, by rw [h.sends.ext_wr]; exact D.amp h.has _ hz⟩

theorem Blade.cleaver (h : D.Blade U d) : D.Cleaver U d := by
  refine ⟨h.sends, D.pole h.has, fun ε he => ?_⟩
  have r := Sends.horizontal (D := D) (W.clear_aid X).strict
  refine ⟨_,_,_,_,r.admits,r.admits,?_,lt_add_of_pos_right _ he⟩
  have q : D.Blade U (fun x => aid X ≫ₐ d x ≫ₐ aid X) := by simpa
  have a := q.has
  rw [r.ext_seq (h.sends.seq r), h.sends.ext_seq r] at a
  exact a

lemma Cleaver.iso (h : D.Cleaver U d) {x} (hx : U x = 0) :
    ∃ e : IsoA X X, e.hom = d x := by
  rw [← h.sends.ext_one x]
  obtain ⟨_,e,_⟩ := h.shield x 1 (by simpa)
  exact ⟨_,e⟩

variable [W.Sylvester]

/-- Dividend on right wire. -/
theorem Cleaver.cleaves (h : D.Cleaver U d) {s : G.Z → Mor Y Y}
    (hy : 0 < W.size Y) (r : D.Rings F s) (e : U.Envelope F) :
    ∃ g, D.Sends g ∧ ∀ x (i : IsoA X X), i.hom = d x → g x = i.inv ⊗ₐ s x := by
  have t := h.trim.wr hy
  have s := h.shield.whisker _ hy
  rw [← h.sends.ext_wr] at t s
  obtain ⟨g,hg,c⟩ := t.division s (h.sends.wr _).admits (r.sends.wl _).admits (r.wl _).tests e
  refine ⟨_, ⟨g,hg,fun _ => rfl⟩, ?_⟩

  intro x i hi
  have a := c.seq x 1
  rw [(h.sends.wr _).ext_one,(r.sends.wl _).ext_one,← hi] at a
  calc
    g x 1 = (g x 1 ≫ₐ i.hom ▷ₐ Y) ≫ₐ i.inv ▷ₐ Y := by
      rw [Mor.seq_assoc,← wr_seq,i.hom_inv,tMap_aid,Mor.seq_aid]
    _ = _ := by rw [a,wl_seq_wr]

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
