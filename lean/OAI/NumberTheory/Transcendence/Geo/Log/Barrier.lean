module

public import OAI.NumberTheory.Transcendence.Geo.Log.Puncture
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Geo.Katz.Jet

public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage

/-!
# A stalk criterion for comparison with open complement

Let a quasi-coherent logarithmic de Rham complex restrict to the
ordinary one off a divisor. Suppose locally near each point we can
write the complement as a puncture and check twisted acyclicity
modulo any power of the boundary equation. Then the map to the
underived direct image is a quasi-isomorphism. This argument is
stalkwise, not about exactness of sections over given affine opens.
-/

open AlgebraicGeometry CategoryTheory Filter Topology Function

noncomputable section

namespace OAI.NumberTheory.Transcendence

private lemma Cx.criterion {C B : Cx} (f : C.Hom B)
    (inj : ∀ i, Injective (f.f i))
    (exact : ∀ (i j) (h : i+1=j) (a : B.E i) b, B.d h a = f.f j b →
      ∃ (z : B.E (i-1)) (y : C.E i), a - B.d (sub_add_cancel i _) z = f.f i y) :
    f.Qiso := by
  intro j
  constructor
  · rw [Cx.Hom.H_inj_iff]
    rintro b _ ⟨a,e⟩
    obtain ⟨z,y,ey⟩ := exact _ _ _ _ _ e
    exact ⟨y,inj j (by rw [← f.comm, ← ey, map_sub, B.d_d, sub_zero, e])⟩
  · rw [Cx.Hom.H_surj_iff]
    intro a ha
    obtain ⟨z,y,ey⟩ := exact _ _ rfl a 0 (by rw [ha.d_zero, map_zero])
    refine ⟨y,inj _ ?_, -z, ?_⟩
    · rw [← f.comm, ← ey, map_sub, B.d_d, ha.d_zero, sub_zero, map_zero]
    · rw [map_neg, ← ey]; abel

namespace Diff

variable {R : Type} [CommRing R] {P : Prelog R} (D : Diff P)
    {i j : ℤ} (h : i+1=j) (z : P.M)

private def twistD (a : D.cdga.Piece i) : D.cdga.Piece j :=
  ⟨D.cdga.twist (D.Dlog z) a,
   h ▸ CDGA.twist_mem (D.Dlog_mem _) a.property⟩

private lemma twistD_smul (a : D.cdga.Piece i) :
    D.twistD h z (P.α z • a) = P.α z • D.cdga.diff h a := by
  ext
  change D.cdga.twist _ (_ • _) = _ • D.cdga.d _
  rw [smul_def, CDGA.twist_mul (D.of_mem _) ((D.d_of _).trans (D.Dx_α _)),
    sub_self, CDGA.twist_def, zero_mul, sub_zero, smul_def]
  rfl

end Diff

namespace DiffSh

variable {X : Scheme.{0}} {P : PrelogSh X.𝒪} {D : DiffSh P} {x : X}
variable {i j : ℤ} (h : i+1=j) {z : P.Raw}
variable (rz : P.sheets.RegAt x z)

include rz

private lemma twist_reg (n : ℕ) {a} (ha : (D.piece i).RegAt x a) :
    (D.piece j).RegAt x (fun p => (D.stalk p).twistD h (z p ^ n) (a p)) := by
  have rn : P.sheets.RegAt x (z ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact P.sheets.regAt_one _
    | succ n ih => rw [pow_succ]; exact ih.mul rz
  have ra := (D.cdga.map_piece_val i).regAt ha
  exact Sheets.regAt_reflect (fun _ r => (D.cdga.map_piece_val j).regAt r)
    (.of_forall fun _ => GA.Piece.val_injective)
    ((D.cdga.map_d.regAt ra).sub ((D.map_Dlog.regAt rn).mul ra))

omit rz

variable {N : ℤ → ModSh X.𝒪}
variable {u : ∀ i, (D.piece i).Hom (N i)}
variable (hp : ∀ i, ModSh.Puncture (u i) x (P.raw z))

include hp rz in
private lemma twist_comm
    (d : ∀ p, N i p → N j p)
    (rd : (N i).sheets.Map (N j).sheets d)
    (comm : ∀ p a, d p (u i p a) = u j p ((D.stalk p).cdga.diff h a))
    (n : ℕ) {b : N i x} {a} (e : u i x a = (P.raw z x)^n • b) :
    u j x ((D.stalk x).twistD h (z x ^ n) a) = (P.raw z x)^n • d x b := by
  obtain ⟨a,ra,rfl⟩ := (D.piece i).exists_regAt a
  obtain ⟨b,rb,rfl⟩ := (N i).exists_regAt b
  have rt := (hp i).reg.pow n
  apply (hp j).target.sep ((u j).regAt (twist_reg h rz n ra)) (rt.smul (rd.regAt rb))
  filter_upwards [((u i).regAt ra).eventuallyEq (rt.smul rb) e, (hp i).iso] with p ep iso pt
  obtain ⟨c,ec⟩ := (iso pt).2 (b p)
  have t : (P.stalk p).α (z p ^ n) = P.raw z p ^ n := map_pow _ _ _
  have ac : a p = (P.stalk p).α (z p ^ n) • c :=
    (iso pt).1 (by rw [map_smul, ec, t]; exact ep)
  change u j p ((D.stalk p).twistD h (z p ^ n) (a p)) = (P.raw z p)^n • d p (b p)
  rw [ac, Diff.twistD_smul, ← ec, comm, map_smul, t]

local notation "δ" => D.stalk x

/-- The acyclicity condition, for all powers of the given token. -/
@[expose] public def Barrier (D : DiffSh P) (x : X) (z : (P.stalk x).M) : Prop :=
  ∀ n : ℕ, (D.stalk x).cdga.TwistExactMod ((D.stalk x).Dlog (z ^ n))
    ((D.stalk x).of ((P.stalk x).α z ^ n))

variable (hb : D.Barrier x (z x)) (q : ∀ i, (D.piece i).QCAt x)

include hp hb q

private lemma barrier_inj (i : ℤ) : Injective (u i x) := by
  rw [injective_iff_map_eq_zero]
  intro a e
  obtain ⟨n,hn⟩ := (hp i).kill (q i) a e
  exact GA.Piece.ext ((hb n).inj a.property (by
    rw [← Diff.smul_def]
    exact congrArg GA.Piece.val hn))

include rz

private lemma barrier_exact
    (d : ∀ {i j : ℤ}, i+1=j → ∀ p, N i p → N j p)
    (rd : ∀ {i j} (h : i+1=j), (N i).sheets.Map (N j).sheets (d h))
    (comm : ∀ {i j} (h : i+1=j) p a, d h p (u i p a) = u j p ((D.stalk p).cdga.diff h a))
    (b : N i x) (a) (e : d h x b = u j x a) :
    ∃ c y, b - d (sub_add_cancel i 1) x c = u i x y := by
  subst j
  obtain ⟨n,k,ek⟩ := (hp i).extend (q i) b
  have dk := twist_comm rfl rz hp _ (rd rfl) (comm rfl) n ek
  rw [e, ← map_smul] at dk
  obtain ⟨l,hl,y,hy,E⟩ := (hb n).exact k.property ⟨a.val,a.property, by
    rw [← Diff.smul_def]
    exact congrArg GA.Piece.val (barrier_inj hp hb q _ dk)⟩
  let l' : (δ).cdga.Piece (i-1) := ⟨l,hl⟩
  let y' : (δ).cdga.Piece i := ⟨y,hy⟩
  obtain ⟨c,ec⟩ := ((hp (i-1)).target.pow_bijective n).2 (u _ x l')
  refine ⟨c,y', ((hp i).target.pow_bijective n).1 ?_⟩
  dsimp only
  rw [smul_sub, ← ek,
    ← twist_comm _ rz hp _ (rd _) (comm _) n ec.symm, ← map_sub, ← map_smul]
  exact congrArg _ (GA.Piece.ext (by rw [← Diff.smul_def] at E; exact E))

end DiffSh

namespace DiffSh

variable {X Y : Scheme.{0}} {P : PrelogSh X.𝒪} {Q : PrelogSh Y.𝒪}
    {D : DiffSh P} {E : DiffSh Q} {f : Y ⟶ X} {φ : P.Map Q f.map𝒪}
    (l : D.Allows E φ)

local notation "F" => TopSite.map f.cts
local notation "T" => Geom.adjoint F l.map.cx rfl

private lemma transpose_adj (i : ℤ) (p : X) (a) :
    (l.pieceMap i).transpose p a = ((T).app p).f i a := by
  let m := (l.pieceMap i).transpose
  let r : (D.piece i).sheets.Hom (f.map𝒪.pushMod (E.piece i)).sheets :=
    ⟨fun x => ((T).app x).f i, (T).map i⟩
  have e : (⟨_, m.good⟩ : (D.piece i).sheets.Hom _) = r :=
    (f.map𝒪.isPush_counitMod _).toSheets.ext fun y b =>
      ((l.pieceMap i).counitMod_transpose y b).trans
        (Cx.Hom.congr_f (l.map.cx.counit_adjoint_app y) b).symm
  exact congrArg (fun k => k p a) e

public lemma Allows.qiso_barrier [IsOpenImmersion f]
    (iso : ∀ i y, Bijective (l.pieceMap i y))
    {x : X} (q : ∀ i, (D.piece i).QCAt x)
    {z : P.Raw} (rz : P.sheets.RegAt x z)
    (hn : ∀ᶠ p in 𝓝 x, p ∈ Set.range f ↔ IsUnit (P.raw z p))
    (hb : D.Barrier x (z x)) :
    ((T).app x).Qiso := by
  have hp := fun i => (l.pieceMap i).puncture (iso i) (P.good.regAt rz) hn
  let B := (F).pushCx E.cdga.cx
  have comm {i j : ℤ} (h : i+1=j) (p : X) (a) :
      (B.stalk p).d h ((l.pieceMap i).transpose p a) =
        (l.pieceMap j).transpose p ((D.stalk p).cdga.diff h a) := by
    rw [transpose_adj, transpose_adj]
    exact ((T).app p).comm h a
  apply Cx.criterion
  · intro i a b e
    apply barrier_inj hp hb q i
    rw [transpose_adj, transpose_adj]
    exact e
  · intro i j h b a e
    obtain ⟨c,y,H⟩ := barrier_exact h rz hp hb q _ B.d_map comm b a
      (e.trans (transpose_adj l j x a).symm)
    exact ⟨c,y,H.trans (transpose_adj l i x y)⟩

end DiffSh
end OAI.NumberTheory.Transcendence
