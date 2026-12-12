module

public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps

/-!
# Functoriality of BET and BETZ

Naturality for pullback (including along a base change) over algebraically
closed fields, as well as compatibility with shifts and connecting maps.

Also base change isomorphisms in étale cohomology along extensions
of algebraically closed fields with embedding into ℂ.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Cell

open Deep

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx
attribute [local implicit_reducible] SFT.forget
variable [ArtinKit] {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {X : Cell (SchFT K)} {Y : Cell (SchFT L)}
    {s : (Sp K).pt ℂ} {t : (Sp L).pt ℂ}
    {p : ℕ} [Fact p.Prime] {i j : ℤ}

/-- Criterion for compatibility of operations with adic comparison. -/
structure BETOp (op : ∀ (A : Type) [CommRing A], Y.HB t A j →ₗ[A] X.HB s A i)
    (et : (Y.etTower p j).Hom (X.etTower p i)) : Prop where
  cast (A : Type) [CommRing A] (y) : X.castB s i ℤ A (op ℤ y) = op A (Y.castB t j ℤ A y)
  square (n : ℕ) (x) :
    X.EB s (ZMod (p^n)) i (et.f n x) =
      op _ (Y.EB t (ZMod (p^n)) j x)

namespace BETOp

variable {op : ∀ (A : Type) [CommRing A], Y.HB t A j →ₗ[A] X.HB s A i}
    {et : (Y.etTower p j).Hom (X.etTower p i)}

lemma lim (h : BETOp op et) (x) :
    X.BETZ s p i (op ℤ x) = et.lim (Y.BETZ t p j x) := by
  rw [BETZ_eq]
  intro n
  rw [ATower.Hom.lim_apply, h.square, EB_BETZ, h.cast]

lemma rat (h : BETOp op et) (x) :
    X.BET s p i (op ℚ x) = et.rat (Y.BET t p j x) := by
  induction x using (Y.isBaseChange_castB t j ℤ ℚ).inductionOn with
  | tmul x => rw [← h.cast, BET_castB, BET_castB, h.lim, et.rat_toRat]
  | smul r x hx =>
    rw [map_smul, map_smul, hx, map_smul]
    exact (map_rat_smul et.rat r _).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end BETOp

namespace Along

variable {u : Sp K ⟶ Sp L}

omit [IsAlgClosed K] [IsAlgClosed L] in
lemma BETOp_pullB (f : Along X Y u) (p : ℕ) [Fact p.Prime]
    (i : ℤ) (h : u.pt s = t) :
    BETOp (fun A _ => f.pullB A i h) (f.pullEtTower p i) where
  cast A _ y := f.postS_pullB i h (algebraMap ℤ A).toAddMonoidHom y
  square n x := f.EB_pullHet (ZMod (p^n)) i h x

lemma BETZ_pullB (f : Along X Y u) (p : ℕ) [Fact p.Prime]
    (i : ℤ) (h : u.pt s = t) (x) :
    X.BETZ s p i (f.pullB ℤ i h x) = f.pullETZ p i (Y.BETZ t p i x) :=
  (f.BETOp_pullB p i h).lim x

lemma BET_pullB (f : Along X Y u) (p : ℕ) [Fact p.Prime]
    (i : ℤ) (h : u.pt s = t) (x) :
    X.BET s p i (f.pullB ℚ i h x) = f.pullET p i (Y.BET t p i x) :=
  (f.BETOp_pullB p i h).rat x

lemma IsCart.bijective_pullHet_of_arch {f : Along X Y u} (hf : f.IsCart)
    (s : (Sp K).pt ℂ) (n : ℕ) [NeZero n] (i : ℤ) :
    Bijective (f.pullHet (ZMod n) i) := by
  rw [← (ArtinKit.EB X s n i).of_comp_iff']
  have h : ⇑(X.EB s (ZMod n) i) ∘ ⇑(f.pullHet (ZMod n) i) =
      ⇑(f.pullB (ZMod n) i (s := s) rfl) ∘ ⇑(Y.EB (u.pt s) (ZMod n) i) :=
    funext (f.EB_pullHet (ZMod n) i rfl)
  rw [h]
  exact (hf.bijective_pullB _ _ rfl).comp (ArtinKit.EB Y (u.pt s) n i)

lemma IsCart.bijective_pullETZ_of_arch {f : Along X Y u} (hf : f.IsCart)
    (s : (Sp K).pt ℂ) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    Bijective (f.pullETZ p i) :=
  (f.pullEtTower p i).lim_bijective fun n => hf.bijective_pullHet_of_arch s (p^n) i

lemma IsCart.bijective_pullET_of_arch {f : Along X Y u} (hf : f.IsCart)
    (s : (Sp K).pt ℂ) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    Bijective (f.pullET p i) :=
  (f.pullEtTower p i).rat_bijective fun n => hf.bijective_pullHet_of_arch s (p^n) i

end Along

variable {Z : Cell (SchFT K)} (s) (p : ℕ) [Fact p.Prime]

omit [IsAlgClosed K] in
lemma BETOp_pullB (i : ℤ) (f : X ⟶ Z) :
    BETOp (fun A _ => pullB s A i f) (pullEtTowerX (SFT.forget _) p i f) where
  cast A _ y := postS_pullS (SFT.anFunctor s) i (algebraMap ℤ A).toAddMonoidHom f y
  square n x := EB_pullEX s (ZMod (p^n)) i f x

omit [IsAlgClosed K] in
lemma BETOp_delta (f : X ⟶ Z) (e : i + 1 = j) :
    BETOp (fun A _ => δB s A f e) (δEtTowerX (SFT.forget _) p f e) where
  cast A _ y := (δS_postS (SFT.anFunctor s) ℤ f (algebraMap ℤ A).toAddMonoidHom e y).symm
  square n x := EB_δEX s (ZMod (p^n)) f e x

variable (X) in
omit [IsAlgClosed K] in
lemma BETOp_shift {d : ℤ} (e : d + j = i) :
    BETOp (fun A _ => (X.shiftB s A e).toLinearMap)
      (X.shiftEtTowerX (SFT.forget _) p e) where
  cast A _ y := (X.shiftS_postS (SFT.anFunctor s) ℤ e (algebraMap ℤ A).toAddMonoidHom y).symm
  square n x := X.EB_shiftEX s (ZMod (p^n)) e x

lemma BETZ_pullB (i : ℤ) (f : X ⟶ Z) (x) :
    X.BETZ s p i (pullB s ℤ i f x) =
      pullETZX (SFT.forget _) p i f (Z.BETZ s p i x) :=
  (BETOp_pullB s p i f).lim x

lemma BETZ_δB (f : X ⟶ Z) (e : i + 1 = j) (x) :
    (cone f).BETZ s p j (δB s ℤ f e x) =
      δETZX (SFT.forget _) p f e (X.BETZ s p i x) :=
  (BETOp_delta s p f e).lim x

lemma BET_pullB (i : ℤ) (f : X ⟶ Z) (x) :
    X.BET s p i (pullB s ℚ i f x) =
      pullETX (SFT.forget _) p i f (Z.BET s p i x) :=
  (BETOp_pullB s p i f).rat x

lemma BET_δB (f : X ⟶ Z) (e : i + 1 = j) (x) :
    (cone f).BET s p j (δB s ℚ f e x) =
      δETX (SFT.forget _) p f e (X.BET s p i x) :=
  (BETOp_delta s p f e).rat x

variable (X)

lemma BETZ_shiftB {d : ℤ} (e : d + j = i) (x) :
    X.BETZ s p j (X.shiftB s ℤ e x) =
      X.shiftETZX (SFT.forget _) p e ((X.shift d).BETZ s p i x) :=
  (X.BETOp_shift s p e).lim x

lemma BET_shiftB {d : ℤ} (e : d + j = i) (x) :
    X.BET s p j (X.shiftB s ℚ e x) =
      X.shiftETX (SFT.forget _) p e ((X.shift d).BET s p i x) :=
  (X.BETOp_shift s p e).rat x

lemma single_EB_BETZ (V : SchFT K) (i : ℤ) (x : (single V).HB s ℤ i) (n : ℕ) :
    Arch.EB V.π s (ZMod (p^n)) i
      ((singleETZX (SFT.forget _) p i V ((single V).BETZ s p i x)) n) =
      (Betti.post _ (algebraMap ℤ (ZMod (p^n))).toAddMonoidHom).H i (singleB s ℤ i V x) := by
  change Arch.EB _ _ _ _ (singleEX (SFT.forget _) (ZMod (p^n)) i V
    (((single V).BETZ s p i x) n)) = _
  rw [EB_singleEX, EB_BETZ]
  exact singleS_postS (SFT.anFunctor s) ℤ (algebraMap ℤ (ZMod (p^n))).toAddMonoidHom x

lemma BETZ_single_const (V : SchFT K) (x : (single V).HB s ℤ 0)
    (h : singleB s ℤ 0 V x = Betti.constClass _ 1) :
    singleETZX (SFT.forget _) p 0 V ((single V).BETZ s p 0 x) =
      (Et.constTower V.X p).lim (ATower.baseLift p 1) := by
  refine ATower.Lim.ext fun n => (Arch.bijective_EB V s (p^n) 0).1 ?_
  erw [single_EB_BETZ, h, Betti.post_constClass,
    ATower.Hom.lim_apply, Et.constTower_f, Arch.EB_constClass V, ATower.baseLift_apply]
  exact congrArg _ ((map_one (algebraMap ℤ (ZMod (p^n)))).trans (map_one (PadicInt.toZModPow n)).symm)

lemma BET_single_const (V : SchFT K) (x : (single V).HB s ℚ 0)
    (h : singleB s ℚ 0 V x = Betti.constClass _ 1) :
    singleETX (SFT.forget _) p 0 V ((single V).BET s p 0 x) =
      (Et.tower V.X p 0).toRat ((Et.constTower V.X p).lim (ATower.baseLift p 1)) := by
  obtain ⟨y, hy⟩ := (singleB s ℤ 0 V).surjective (Betti.constClass _ 1)
  have e : (single V).castB s 0 ℤ ℚ y = x := by
    apply (singleB s ℚ 0 V).injective
    rw [h, castB_apply]
    erw [singleS_postS, hy, Betti.post_constClass]
    exact congrArg _ (map_one (algebraMap ℤ ℚ))
  rw [← e, BET_castB, singleETX_apply, ATower.Hom.rat_toRat, ← singleETZX_apply,
    BETZ_single_const _ _ _ _ hy]
  rfl

end OAI.NumberTheory.Transcendence.Cell
