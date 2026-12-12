module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Refinement
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Sky
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate
import OAI.NumberTheory.Transcendence.MixedTate.BG.Geometry

/-!
# Test cells on affines

A subset of the cells generating motivic relations, confined to
smooth affines (line included on these for `AffTest`, not `AffEt`).
Putting together our previous Yoneda and excision results.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.DA

open Cell MixedTate.BG

variable {k : Type} [Field k]

inductive AffProbe : Cell (SmFT k) → Prop
  | sp (A : Aff k) : AffProbe (single A.sp)

inductive AllProbe : Cell (SmFT k) → Prop
  | scheme (X : SmFT k) : AllProbe (single X)

inductive AffEt : Cell (SmFT k) → Prop
  | rat (A : Aff k) (n : ℕ) (hn : n ≠ 0) : AffEt (cone (n • 𝟙 (single A.sp)))
  | empty (A : Aff k) [Subsingleton A.R] : AffEt (single A.sp)
  | nis (p : Patch k) :
      AffEt (cone (pairMap p.j.sp p.i.sp p.g.sp p.f.sp p.sp_sq))
  | gal (p : GalCover k) :
      AffEt (cone (galMap p.f.sp (fun i => (p.σ i).sp) p.σ_f_sp))

inductive AffTest : Cell (SmFT k) → Prop
  | et {A} : AffEt A → AffTest A
  | line (A : Aff k) : AffTest (pair (SmFT.fst A.sp (SmFT.line k)))

lemma patch_nis (p : Patch k) :
    IsNisExcision p.i.sp.base.hom p.f.sp.base.hom := by
  refine ⟨p.i_open,p.f_et,?_⟩
  intro K _ x hx
  obtain ⟨f,e,u⟩ := p.outside x.hom (fun ⟨g,h⟩ => hx ⟨⟨g⟩,Scheme.pt.ext h⟩)
  exact ⟨⟨f⟩,Scheme.pt.ext e,fun y h => Scheme.pt.ext (u y.hom (congrArg Scheme.pt.hom h))⟩

lemma cover_gal (p : GalCover k) : SmFT.Gal p.f.sp (fun i => (p.σ i).sp) := by
  refine ⟨p.f_fin,p.f_et,p.f_surj,p.σ_f_sp,?_,?_⟩
  · intro i
    obtain ⟨e,h⟩ := p.perm i
    exact ⟨e,fun j => by rw [← Aff.comp_sp, h]⟩
  · intro K _ x y h
    obtain ⟨i,e,u⟩ := p.transitive x.hom y.hom (congrArg Scheme.pt.hom h)
    exact ⟨i,Scheme.pt.ext e,fun j w => u j (congrArg Scheme.pt.hom w)⟩

variable {A : Cell (SmFT k)}

lemma AffEt.rel (h : AffEt A) : EtRel A := by
  cases h with
  | rat A n hn => exact .rat _ _ hn
  | empty A => exact .empty _ (inferInstanceAs (IsEmpty (PrimeSpectrum A.R)))
  | nis p => exact .nis (patch_nis p) p.pb
  | gal p => exact .gal (cover_gal p)

lemma AffTest.test (h : AffTest A) : DAgm.Test A := by
  cases h with
  | et e => exact e.rel.test
  | line A => exact .line _

lemma thick_aff_single (X : SmFT k) [IsAffine X.X] : Thick AffProbe (single X) := by
  obtain ⟨A,⟨e⟩⟩ := Aff.of_affine X
  exact .of_iso (singleIso e.symm) (.of (.sp A))

lemma thick_aff (a : A.AllAffine) : Thick AffProbe A :=
  A.attachInduction (fun _ X => IsAffine X.X) .empty
    (fun _ _ b _ X _ _ f => .cone f (.shift _ (thick_aff_single X)) b)
    (fun e => Thick.of_iso e.symm) a

lemma thick_all (A : Cell (SmFT k)) : Thick AllProbe A :=
  A.coneInduction .empty
    (fun _ b X _ f => .cone f (.shift _ (.of (.scheme X))) b)
    (fun _ _ e => Thick.of_iso e.symm)

lemma supported_affEt : Supported (k := k) AffProbe AffEt := by
  intro A a
  have s (B : Aff k) : Thick AffProbe (single B.sp) := .of (.sp B)
  cases a with
  | rat B => exact .cone _ (s _) (s _)
  | empty B => exact s B
  | nis p => exact .cone _ (.cone _ (s _) (s _)) (.cone _ (s _) (s _))
  | gal p => exact .cone _ (.cone _ (s _) (s _)) (.cone _ (s _) (s _))

lemma supported_affTest : Supported (k := k) AffProbe AffTest := by
  rintro A (e|B)
  · exact supported_affEt _ e
  · have : IsAffine B.sp.X := inferInstanceAs (IsAffine (Sp B.R))
    exact thick_aff (allAffine_pair _)

lemma affine_local_acyclic {P : PSh k} (h : DAgm.IsAffineLocal P)
    (a : Thick AffTest A) : (A.coh P).Acyclic := by
  refine a.acyclic P ?_
  rintro _ (e|B)
  · cases e with
    | rat B n hn => exact acyclic_cone_nsmul_id _ _ (fun _ => h.rat B) n hn
    | empty B => exact (acyclic_single_iff ..).mpr (h.empty B)
    | nis p =>
      rw [← qiso_pull_iff, qiso_pull_pairMap_iff]
      exact h.nis p
    | gal p =>
      rw [← qiso_pull_iff]
      exact qiso_pull_galMap _ _ _ _ (h.rat _) (h.rat _) (h.gal p)
  · exact (acyclic_pair_iff ..).mpr (h.line B)

lemma affine_local_pull {P : PSh k} (h : DAgm.IsAffineLocal P)
    {B : Cell (SmFT k)} {s : A ⟶ B} (a : weak AffTest s) : (pull P s).Qiso :=
  (qiso_pull_iff ..).mpr (affine_local_acyclic h a)

lemma gen_of_test (a : DAgm.Test A) : Gen k ((cellY (SmFT k)).obj A) := by
  obtain a | ⟨X,rfl⟩ := test_cases a
  · exact .etale A.yoneda (etale_zero (.of a))
  · exact .line _

lemma acyclic_of_test (a : DAgm.Test A) : acyclic k ((cellY (SmFT k)).obj A) :=
  Verdier.le_localHull _ _ (gen_of_test a)

end OAI.NumberTheory.Transcendence.DA
