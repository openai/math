module

public import OAI.NumberTheory.Langlands.Reel.Quality
public import OAI.NumberTheory.Langlands.Origins
public import OAI.NumberTheory.Langlands.Reel.Inks
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.Reel.Film

/-!
# Building reel stock
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands
open _root_.Filter

namespace Hub
variable (D : Hub)

/-- ℓ-adic cyclotomic value in the local integers. -/
def cyc : AbsGal ℚ →ₜ* integers D.K := by
  letI := resAlgebra D.K
  let f := (algebraMap _ D.K).toMonoidHom.comp (cycloQ ℚ D.ℓ.val).toMonoidHom
  have h σ : ‖f σ‖ ≤ 1 := by
    change ‖algebraMap _ D.K _‖ ≤ _
    rw [norm_algebraMap']
    exact (cyclo ℚ D.ℓ.val σ).val.prop
  refine ⟨f.codRestrict _ h, ?_⟩
  exact ((isometry_algebraMap _ D.K).continuous.comp (cycloQ ℚ D.ℓ.val).continuous).subtype_mk _

end Hub

namespace Reel

open RepresentationTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]


/-- Arithmetic supply used for packet printing. -/
structure Stock : Prop where
  width (D : Hub) : Width D
  fine (q : LieQuotient K) :
    ∀ᶠ p in cofinite, goodPrime K (FinPlace.ratEquiv.symm p) q.kernel
  cyclo (D : Hub) (O : Origins K) :
    ∀ᶠ p in cofinite,
      D.cyc (GalCompact.gal K (O.lift p)) = (p.val : integers D.K) ∧
      goodPrime K (FinPlace.ratEquiv.symm p) {k | D.cyc (GalCompact.gal K k) = 1}
  quality {D : Hub} (C : Reel K) {O : Origins K} :
    C.Realizes O → Price D C.F → ImagQuad C.hue → C.good ∈ cofinite → D.ℓ ∉ C.good →
      C.Quality D.ℓ

variable {K} {D : Hub} {C : Reel K}

/-- Identification of cyclotomic levels. -/
def Film.Standard (F : C.Film D) : Prop :=
  ∀ k g, (F.omega k ((C.F k).proj g)).val = Word.mk k (D.cyc g)

private def cyl (D : Hub) (M : GField) : Ink D M.U :=
  { ι := Unit, mat := MatRep.line (D.cyc.toMonoidHom.comp M.U.subtype) }


private lemma cyl_entry {M : GField} (g : M.U) (i j) : (cyl D M).mat g i j = D.cyc g :=
  MatRep.line_entry _ _ _ _

lemma Ink.Hit.down {S} {a : Ink D S} {m n F} (h : a.Hit n F) (hm : m ≤ n) :
    a.Hit m F := fun _ _ e => a.down hm (h _ _ e)

omit [Stabilizers K] in
private lemma film (h : ∀ k, (cyl D C.mask).Hit k (C.F k))
    (read : ∀ p ∈ C.good, D.cyc (GalCompact.gal K (C.lift p)) = p.val) :
    ∃ F : C.Film D, F.Standard ∧ F.Valid := by
  have step k : ∃ f : C.A k →* (D.W k)ˣ, ∀ g, (f ((C.F k).proj g)).val = Word.mk k (D.cyc g) := by
    let u := ((Word.mk k).toMonoidHom.comp D.cyc.toMonoidHom).toHomUnits
    have t : (C.F k).proj.ker ≤ u.ker := by
      intro g hg
      have m := LField.U_le.mpr (C.mask_le_F k) ((GField.proj_eq_one _).mp hg)
      refine Units.ext ?_
      have e := Matrix.ext_iff.mpr (h k ⟨g,m⟩ 1
        (by rw [OneMemClass.coe_one,map_one]; exact hg)) () ()
      erw [map_one, Matrix.one_apply_eq] at e
      change Word.mk k ((cyl D C.mask).mat _ () ()) = _ at e
      erw [cyl_entry] at e
      exact e
    obtain ⟨r,hr⟩ := (C.F k).surjective_proj.hasRightInverse
    refine ⟨(C.F k).proj.liftOfRightInverse r hr ⟨_,t⟩,fun g => ?_⟩
    rw [MonoidHom.liftOfRightInverse_comp_apply]; rfl
  choose f e using step
  refine ⟨⟨f⟩,e,fun k p hp => ?_⟩
  rw [phi,label_proj,GalCompact.artin_apply]
  exact (e _ _).trans (by rw [read _ hp,map_natCast])

lemma guard_iff (F : GField) (p : Nat.Primes) :
    Guard K F p ↔ goodPrime K (FinPlace.ratEquiv.symm p) (LieQuotient.artin K F).kernel := by
  rw [LieQuotient.kernel_artin]
  unfold Guard
  exact congrArg (goodPrime K _) (Set.ext fun k => (F.proj_eq_one).symm) |>.to_iff

/-- Supply for the reel and film. -/
structure Batch (F : C.Film D) (O : Origins K) (M H E : GField) (s : Set Nat.Primes) :
    Prop where
  quality : C.Quality D.ℓ
  realizes : C.Realizes O
  film : F.Valid
  standard : F.Standard
  mask : C.mask = M
  hue : C.hue = H
  cover : LieQuotient.artin K (C.F 0) ≤ C.base
  extra : E ≤ C.F 0
  good : C.good ⊆ s

/-- Recorded quantities can be continuous matrix representations on the
fixed normal mask. Request any extra number of digits. -/
theorem Stock.batch (stk : Stock K)
    {S : OpenSubgroup (AbsGal ℚ)} {I : Type} [Finite I] (a : I → Ink D S)
    (c : ∀ i, Continuous (a i).mat) (qa : ∀ i, ∀ᶠ p in cofinite, (a i).Quiet K p)
    (O : Origins K) (M H E : GField) (hm : M.U = S) (hh : ImagQuad H)
    {s : Set Nat.Primes} (hs : s ∈ cofinite) (e : ℕ) (q : LieQuotient K) :
    ∃ (C : Reel K) (F : C.Film D), Batch F O M H E s ∧ q ≤ C.base ∧
      ∀ i k, (a i).Hit (e+k) (C.F k) := by
  subst S

  let b : Option I → Ink D M.U := fun x => Option.elim x (cyl D M) a
  have cb : ∀ i, Continuous (b i).mat := by
    rintro (_|i)
    · exact continuous_matrix fun m n => (D.cyc.continuous.comp continuous_subtype_val).congr
        (fun _ => (cyl_entry _ m n).symm)
    exact c i
  let L := M ⊔ H ⊔ E
  obtain ⟨G,price,r⟩ := record_family (K := K) b cb L (stk.width D) (Nat.succ_pos e)
  have m k : M ≤ G k := le_sup_left.trans (le_sup_left.trans (r k).1)
  have h k : H ≤ G k := le_sup_right.trans (le_sup_left.trans (r k).1)
  let base := q ⊔ LieQuotient.artin K (G 0)
  let good := {p ∈ s | p ≠ D.ℓ ∧
    D.cyc (GalCompact.gal K (O.lift p)) = p.val ∧
    goodPrime K (FinPlace.ratEquiv.symm p) base.kernel ∧ ∀ k, Guard K (G k) p}
  have gf : good ∈ cofinite := by
    filter_upwards [hs, show ∀ᶠ p in cofinite, p ≠ D.ℓ from by simp [eventually_cofinite], stk.cyclo D O, stk.fine base,
      eventually_all.mpr qa, stk.fine (LieQuotient.artin K M),
      stk.fine (LieQuotient.artin K L)]
      with p ps pn cyc pg qi pm pl
    refine ⟨ps,pn,cyc.1,pg,fun k => (r k).2.2 p ?_ ((guard_iff ..).mpr pl)⟩
    rintro (_|i)
    · intro x hx y hy
      refine ⟨(guard_iff ..).mpr pm x hx y hy, ?_⟩
      apply Matrix.ext
      rintro ⟨⟩ ⟨⟩
      exact (cyl_entry ..).trans (cyc.2 x hx y hy)
    exact qi i

  let C : Reel K :=
    ⟨base,M,H,(LieQuotient.artin_mono K (m 0)).trans le_sup_right,
     (LieQuotient.artin_mono K (h 0)).trans le_sup_right,G,m,h,good,O.lift⟩
  have rz : C.Realizes O := by
    refine ⟨rfl,fun {p} hp k => ?_⟩
    rw [Reel.q,LieQuotient.kernel_sup]
    intro x hx y hy
    exact ⟨hp.2.2.2.1 x hx y hy, (guard_iff ..).mp (hp.2.2.2.2 k) x hx y hy⟩
  obtain ⟨F,f,f'⟩ := film (C := C) (D := D)
    (fun k => ((r k).2.1 none).down (by omega)) (fun p hp => hp.2.2.1)
  exact ⟨C,F,⟨stk.quality C rz price hh gf (fun h => h.2.1 rfl), rz,f',f,
    rfl,rfl,le_sup_right, le_sup_right.trans (r _).1,fun _ hp => hp.1⟩,
    le_sup_left, fun i k => ((r k).2.1 (some i)).down (by omega)⟩

end Reel
end OAI.NumberTheory.Langlands
