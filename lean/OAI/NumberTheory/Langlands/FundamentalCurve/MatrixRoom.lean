module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Closed
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Size
import OAI.NumberTheory.Langlands.WideA.AbelWide
import OAI.NumberTheory.Langlands.BiproData.BiproEnd

/-!
# Matrix room

Within states there are fresh rows on which to place a matrix algebra.
The size bound is automatic given packing: each word folds onto one
row, and one-row operators can be encoded by tokens.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Cardinal

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {m : M → Model k P}
variable (B : Stage m)

theorem small_envWord_single (i : P.I) : #(B.envWord {i}) ≤ P.κ := by
  let g (x : B.envWord {i}) : Seeds m i := Seeds.single (fun a y => y = x.val a)
    (by rintro a _ rfl; exact Safe.supp x.property a)
    (by rintro _ _ _ rfl rfl; exact Commute.refl _)
  have hinj : Function.Injective (fun x => (g x).token) := by
    intro x y e
    apply Subtype.ext
    funext a
    have h := (g x).seed_token (a := a) ⟨rfl,rfl⟩
    rw [show (g x).token = _ from e] at h
    obtain ⟨_,_,⟨rfl,rfl⟩,p,hi,-,hx⟩ := h
    rw [← hx, (m a).move_congr (q := 1) (Safe.supp y.property a)
      (by simpa using hi), (m a).move_one]
  have h : Function.Surjective B.color := by
    intro c
    obtain ⟨⟨j,hj⟩⟩ := mk_ne_zero_iff.mp (zero_le.trans_lt (P.large.trans_eq (B.full c).symm)).ne'
    exact ⟨j,hj⟩
  exact (mk_le_of_injective hinj).trans ((mk_le_of_surjective h).trans P.size)

theorem Merges.small_env {B : Stage m} {ok} (h : B.Merges ok) : #B.env ≤ P.κ := by
  classical
  have hk := (aleph0_lt_continuum.trans P.large).le
  let forget (z : Σ s, B.envWord s) : B.env :=
    ⟨z.snd.val, Safe.mem_env z.snd.property⟩
  have sur : Function.Surjective forget := by
    intro x
    obtain ⟨s, hx⟩ := mem_env_iff.mp x.property
    exact ⟨⟨s,x.val,hx⟩,rfl⟩
  refine (mk_le_of_surjective sur).trans
    (Size.sigma_bound hk (Size.finset_bound hk P.size) fun s => ?_)
  obtain ⟨f,i,-,hm,hc⟩ := h.pack ↑s ∅
    (mk_le_aleph0.trans aleph0_lt_continuum.le)
    (lt_of_le_of_lt mk_le_aleph0 (aleph0_lt_continuum.trans P.large))
    (by simp)
  have sub : s.image f.row ⊆ {i} := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_singleton.mpr (hm.row a ha)
  let g (x : B.envWord s) : B.envWord {i} := ⟨f.total x, (hc x.property).mono sub⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext
    (f.total_injective (congrArg Subtype.val e))
  exact (mk_le_of_injective inj).trans (B.small_envWord_single i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires
open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable (W : Wires A k) [W.Laws]

private def wide : WideA W.C where
  allows := W.score.Clear
  zero _ _ := W.score.clear_zero
  neg _ _ _ h := h.neg
  add _ _ _ _ h h' := h.add h'
  id := W.clear_aid
  seq _ _ _ _ _ h h' := h.seq h'
  fst := W.clear_fst
  snd := W.clear_snd
  inl := W.clear_inl
  inr := W.clear_inr

private def sm (X : W.wide.cat) : k →+* Mor X X where
  toFun a := W.wide.arrow (W.clear_scalar a X)
  map_add' _ _ := W.wide.faithful (W.scalar_add ..)
  map_one' := W.wide.faithful (W.scalar_one _)
  map_mul' _ _ := W.wide.faithful (W.scalar_mul ..)
  map_zero' := W.wide.faithful (by
    change W.scalar 0 (W.wide.incl X) = 0
    have h := W.scalar_add 0 0 (W.wide.incl X)
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm))

private theorem inject_matrix (I : Type) [Fintype I] [DecidableEq I] (i : I) :
    ∃ (Y : W.Live) (m : Matrix I I k →+* Mor Y.val Y.val),
      (∀ a, m (algebraMap k _ a) = W.scalar a Y.val) ∧ (∀ x, W.score.Clear (m x)) := by
  let U := W.wide.of (tUnit W.C)
  let f := W.wide.incl
  let p := biproData (fun _ : I => U)
  have pos : 0 < W.size (f p.obj) := by
    have h := (W.seq.rank_left (f.map (p.incl i)) (f.map (p.proj i))).trans (W.rank_le_tgt _)
    rw [← f.map_seq, p.diag, f.map_aid, rank_aid] at h
    exact (zero_lt_one.trans_eq W.size_unit.symm).trans_le h
  let m := p.ofMatrixEquiv.toRingHom.comp (W.sm U).mapMatrix
  refine ⟨⟨f p.obj,pos⟩,(f.endHom _).comp m, fun a => ?_,
    fun x => W.wide.allows_incl (m x)⟩
  refine congrArg f.map (show m (algebraMap k _ a) = W.sm p.obj a from ?_)
  apply p.toMatrix_injective p
  change p.toMatrix p (p.ofMatrix p _) = _
  rw [p.toMatrix_ofMatrix]
  ext r c
  change W.sm U (algebraMap k (Matrix I I k) a r c) =
    p.incl c ≫ₐ W.sm p.obj a ≫ₐ p.proj r
  have nat : W.sm p.obj a ≫ₐ p.proj r = p.proj r ≫ₐ W.sm U a :=
    W.wide.faithful (W.scalar_nat a (f.map (p.proj r)))
  rw [nat, ← Mor.seq_assoc, Matrix.algebraMap_matrix_apply]
  by_cases e : r = c
  · subst c; rw [p.diag]; simp
  · rw [p.off (Ne.symm e)]; simp [e]

namespace Frame

variable {W} {P : Pool W.Live} {d : Model k P} {M : Type} {m : M → Model k P}
variable {B : Stage m} {F : W.Frame d}

theorem ReaderHasClear.matrixRoom {R : (a : M) → F.Reader (m a)}
    (h : ReaderHasClear R B) (sound : F.Sound) {ok} (pack : B.Merges ok) :
    B.MatrixRoom := by
  refine ⟨pack.small_env, fun n => ?_⟩
  obtain ⟨Y,g,gs,gc⟩ := inject_matrix W (Fin (n+1)) 0
  refine ⟨Token.empty m Y, fun i hi => ?_⟩
  let w := P.single Y i (by rw [← B.wire i, hi]; rfl)
  let q := (sound.putHom w).comp g
  have lift x : ∃ y : B.envWord {i}, ∀ a, (R a).rep (fun _ => q x) (y.val a) := by
    obtain ⟨y, hy, hrep⟩ := h w (g x) (gc x)
    have safe : B.Safe {i} y := by
      refine ⟨by simpa [w] using hy, ?_⟩
      intro a j hj
      rw [Finset.mem_singleton.mp hj, hi]
      intro _ _ hx
      exact False.elim hx
    exact ⟨⟨y,safe⟩,hrep⟩
  choose f hf using lift
  have alg b : f (algebraMap k _ b) = algebraMap k _ b := by
    apply Subtype.ext
    funext a
    apply (R a).unique (hf _ a)
    rw [show q (algebraMap k _ b) = algebraMap k _ b from
      (congrArg (F.put w) (gs b)).trans (sound.scalar w b)]
    exact (R a).scalar b
  refine ⟨{ toFun := f
            map_zero' := by simpa using alg 0
            map_one' := by simpa using alg 1
            map_add' := ?_
            map_mul' := ?_
            commutes' := alg }⟩
  all_goals
    intro x y
    apply Subtype.ext
    funext a
    apply (R a).unique (hf _ a)
  · rw [map_mul]; exact (R a).mul (hf x a) (hf y a)
  · rw [map_add]; exact (R a).add (hf x a) (hf y a)

theorem HasClear.matrixRoom {B : Stage (fun _ : M => d)}
    (h : F.HasClear B) (sound : F.Sound) {ok} (pack : B.Merges ok) :
    B.MatrixRoom := by
  refine ReaderHasClear.matrixRoom (R := fun _ => F.genericReader) ?_ sound pack
  exact fun w x hx => ⟨_, h w x hx, fun _ _ => rfl⟩
