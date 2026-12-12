module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Tray
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Coalgebra

/-!
# Integral period evaluation: maps and sheaf

The concrete change-of-coefficient maps (`map`, `lower`, and `φ`) on the
period tray, and their functorialities. In particular the crystalline
Frobenius lifts ordinary Frobenius on the coarse residue as a **log**
map. Underlying ring maps are definitionally the PD ones.

Given a PLRingSh satisfying the stalkwise FontaineBase and PMRoots
conditions, produces a TraySh of period trays (`sh`), with anchor.
Construction: lift to germs using local initiality; coalgebra axioms follow
from checking on anchors. The maps also work with sheaves, across sites
(`mapSh`, `lowerSh`, `φSh`, `constants`), and initiality lifts too.
`τ_src`, `τ_sheets`, `symbol_sheets` give regularity of the power
representatives. The underlying CDGA sheaf is the pure degree-zero
one on `PDSh`; `ofConst` is the ring map from constants even when
not given log constants.

Performance tip: `attribute [local irreducible] PM.tray` where possible,
e.g. calculations about maps as such. Helps prevent expensive deep
ring unfolding e.g. in failed defeq between stalks at `q` and
`Geom.id _ q` (during elaboration).
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.Deep.PM

open Cut

universe u v w

section Maps
variable (p : ℕ) [Fact p.Prime] {P : PLRing.{u,u}} {Q : PLRing.{v,v}} {R : PLRing.{w,w}}
variable [FontaineBase p P.A] [PMRoots p P.log]
variable [FontaineBase p Q.A] [PMRoots p Q.log]
variable [FontaineBase p R.A] [PMRoots p R.log]
variable (s : Cut) (n : ℕ)

/-! ## Change of log pair -/

section

variable (f : P.Hom Q)

/-- Tray map induced by a log map on input. -/
def map : (tray p P s n).Hom (tray p Q s n) :=
  realize _
    ((iso p Q s n).map.comp (map_filtration f.ring))
    ((anchor p Q s n).comp f)
    ((anchor_extends p Q s n).map f.ring)

lemma map_anchor :
    (map p s n f).res.comp (anchor p P s n) = (anchor p Q s n).comp f :=
  realize_anchor ..

lemma map_f : (map p s n f).f = PD.map p s.len n f.ring := rfl

lemma map_equiv (x) :
    (map p s n f).f0 (equiv p P s n x) =
      equiv p Q s n (PD.map p s.len n f.ring x) := rfl

lemma map_reduce (x) :
    (map p s n f).res.ring (reduce p P s n x) =
      reduce p Q s n (PD.map p s.len n f.ring x) :=
  res_reduce _ _

lemma map_symbol (x) :
    (map p s n f).map (symbol p P s n x) = symbol p Q s n (f.map x) := by
  obtain ⟨y,hy⟩ := (tray p Q s n).red_map_surjective ((anchor p Q s n).map (f.map x))
  rw [symbol_lift (f.map x) y hy]
  apply symbol_image
  exact hy.trans (PLRing.Hom.congr_map (map_anchor p s n f).symm x)

lemma map_id : map p s n (.id P) = .id _ :=
  ext (by rw [map_anchor, Tray.Hom.id_res]; rfl)

lemma map_comp (g : Q.Hom R) :
    map p s n (g.comp f) = (map p s n g).comp (map p s n f) :=
  ext (by
    rw [map_anchor, Tray.Hom.comp_res, PLRing.Hom.comp_assoc,
      map_anchor, ← PLRing.Hom.comp_assoc _ (anchor p Q s n), map_anchor]
    rfl)

lemma map_isIso (h : f.IsIso) : (map p s n f).IsIso :=
  Tray.Hom.isIso (σ := map p s n (f.symm h))
    (by rw [← map_comp, PLRing.Hom.symm_comp, map_id])
    (by rw [← map_comp, PLRing.Hom.comp_symm, map_id])

end

/-! ## Transitions -/

section
variable (P) {s n} {t : Cut} {m : ℕ}
variable (k : t ≤ s) (h : m ≤ n)

/-- Decrease cutoff and/or exponent. -/
def lower : (tray p P s n).Hom (tray p P t m) :=
  realize _
    ((iso p P t m).map.comp (lower_filtration k h))
    (anchor p P t m)
    ((anchor_extends p P t m).lower _ _)

lemma lower_anchor :
    (lower p P k h).res.comp (anchor p P s n) = anchor p P t m :=
  realize_anchor ..

lemma lower_f :
    (lower p P k h).f = PD.lower (len_mono k) (by exact_mod_cast h) := rfl

lemma lower_equiv (x) :
    (lower p P k h).f0 (equiv p P s n x) =
      equiv p P t m (PD.lower (len_mono k) (by exact_mod_cast h) x) := rfl

lemma lower_reduce (x) :
    (lower p P k h).res.ring (reduce p P s n x) =
      reduce p P t m (PD.lower (len_mono k) (by exact_mod_cast h) x) :=
  res_reduce _ _

lemma lower_symbol (x) :
    (lower p P k h).map (symbol p P s n x) = symbol p P t m x ^ (p ^ (n-m)) := by
  obtain ⟨y,hy⟩ := (tray p P t m).red_map_surjective ((anchor p P t m).map x)
  rw [symbol_lift x y hy, ← pow_mul, ← pow_add, Nat.add_sub_of_le h]
  apply symbol_image
  exact hy.trans (PLRing.Hom.congr_map (lower_anchor p P k h).symm x)

variable (s n) in
lemma lower_self : lower p P (le_refl s) (le_refl n) = .id _ :=
  ext (by rw [lower_anchor, Tray.Hom.id_res]; rfl)

lemma lower_lower {r : Cut} {d : ℕ} (k' : r ≤ t) (h' : d ≤ m) :
    (lower p P k' h').comp (lower p P k h) = lower p P (k'.trans k) (h'.trans h) :=
  ext (by rw [Tray.Hom.comp_res, PLRing.Hom.comp_assoc, lower_anchor,
    lower_anchor, lower_anchor])

variable {P} in
lemma lower_map (f : P.Hom Q) :
    (lower p Q k h).comp (map p s n f) = (map p t m f).comp (lower p P k h) :=
  ext (by rw [Tray.Hom.comp_res, Tray.Hom.comp_res, PLRing.Hom.comp_assoc,
    PLRing.Hom.comp_assoc (map p t m f).res, map_anchor, lower_anchor,
    ← PLRing.Hom.comp_assoc, lower_anchor, map_anchor])

end

section
variable (P)

lemma lower_relax_f (x) :
    (lower p P (le_fine (s := s) |>.mpr le_rfl) (le_refl n)).f x = x :=
  PD.lower_self x

lemma lower_relax_map (x) :
    (lower p P (le_fine (s := s) |>.mpr le_rfl) (le_refl n)).map x = x := by
  obtain ⟨m,z,rfl,hz⟩ := symbol_unit_repr x
  rw [map_mul, lower_symbol, Nat.sub_self, pow_zero, pow_one]
  refine congrArg (symbol p P s n m * ·) ?_
  symm
  apply (chart_isLog p P s.len n).inj hz
  let u := lower p P (le_fine (s := s) |>.mpr le_rfl) (le_refl n)
  exact (lower_relax_f p P s n _).symm.trans
    (congrArg GA.Piece.val (u.comm z)).symm

end

/-! ## Frobenius -/

section
variable (P)

/-- Simultaneous power map on the coarse residue. -/
def power : (tray p P .coarse n).res.Hom (tray p P .coarse n).res where
  ring := {
    powMonoidHom p with
    map_zero' := zero_pow (NeZero.ne p)
    map_add' x y := by
      change (x + y) ^ p = x ^ p + y ^ p
      rw [add_pow_prime_eq (Fact.out (p := p.Prime)), coarse_char]
      simp }
  log := ⟨powMonoidHom p, fun _ => map_pow ..⟩

lemma power_ring (x) : (power p P n).ring x = x ^ p := rfl

lemma power_map (x) : (power p P n).map x = x ^ p := rfl

lemma reduce_φ (x) :
    reduce p P .coarse n (PD.φ x) = reduce p P .coarse n x ^ p := by
  have := map_dvd (reduce p P .coarse n) (PD.φ_mod x)
  rwa [map_natCast, coarse_char, zero_dvd_iff, map_sub, sub_eq_zero, map_pow] at this

/-- Frobenius on the period tray (coarse version only). -/
def φ : (tray p P .coarse n).Hom (tray p P .coarse n) :=
  realize _
    ((iso p P .coarse n).map.comp φ_filtration)
    ((power p P n).comp (anchor p P .coarse n))
    (fun x a ha =>
      (reduce_φ _ _ _ _).trans (congrArg (· ^ p) (anchor_extends p P .coarse n x a ha)))

lemma φ_f : (φ p P n).f = PD.φ := rfl

lemma φ_res : (φ p P n).res = power p P n :=
  anchor_ext (tray p P .coarse n).res_isLog (realize_anchor ..)

lemma φ_equiv (x) :
    (φ p P n).f0 (equiv p P .coarse n x) = equiv p P .coarse n (PD.φ x) := rfl

lemma φ_symbol (x) :
    (φ p P n).map (symbol p P .coarse n x) = symbol p P .coarse n x ^ p := by
  obtain ⟨y,hy⟩ := (tray p P .coarse n).red_map_surjective ((anchor p P .coarse n).map x)
  have hp : (tray p P .coarse n).redM (y ^ p) =
      (φ p P n).res.map ((anchor p P .coarse n).map x) := by
    rw [φ_res, map_pow, hy, power_map]
  rw [symbol_image _ x (y ^ p) hp, symbol_lift x y hy, pow_right_comm]

variable {P n}

lemma φ_natural {m : ℕ} (u : (tray p P .coarse n).Hom (tray p Q .coarse m)) :
    (φ p Q m).comp u = u.comp (φ p P n) := by
  apply ext
  rw [Tray.Hom.comp_res, Tray.Hom.comp_res, φ_res, φ_res]
  exact PLRing.Hom.ext
    (RingHom.ext fun x => (map_pow u.res.ring _ p).symm)
    (MonoidHom.ext fun x => (map_pow u.res.map _ p).symm)

end

end Maps

/-! ## The sheaf -/

variable {S T U : Site}

attribute [local implicit_reducible] Geom.id Geom.comp

open Site (G)

lemma fits_germs {p : ℕ} [Fact p.Prime] {s : Cut} {n : ℕ}
    (A : S.pt → Tray) (h : ∀ q, Fits p s n (A q)) (q : S.pt) :
    Fits p s n (G.tray A q) where
  atLen := G.tray_at A (fun q => (h q).atLen) q
  killed := by
    change (p : G.GT A q)^n = 0
    have hk (q) : ((p^n : ℕ) : A q) = 0 := by rw [Nat.cast_pow,(h q).killed]
    rw [← Nat.cast_pow, ← G.global_natCast]
    simp only [hk, G.global_zero]
  coarse_mem hs := by
    rw [← map_natCast (G.trayD0 A q), G.trayD0_mem, ← G.global_natCast]
    exact G.pred_global _ fun q => (h q).coarse_mem hs
  coarse_le hs i := by
    intro x hx
    obtain ⟨y,rfl⟩ := (G.trayD0 A q).surjective x
    rw [G.trayD0_mem] at hx
    exact (G.BuildTray.mem_fil ..).mpr
      (hx.mono fun q _ hy => (h q).coarse_le hs i hy)
  coarse_appr hs i := by
    rw [← map_natCast (G.trayD0 A q) p, ← G.global_natCast, G.tray_pd, G.map_global]
    · simp only [fun q => (h q).coarse_appr hs i, G.global_natCast, map_natCast]
    · exact G.pred_global _ fun q => (h q).coarse_mem hs

variable (p : ℕ) [Fact p.Prime]
variable (P : PLRingSh.{_,u,u} S)
variable [∀ q, FontaineBase p (P.stalk q).A] [∀ q, PMRoots p (P.stalk q).log]
variable (s : Cut) (n : ℕ)

namespace Sheaf

abbrev stalk (q : S.pt) := tray p (P.stalk q) s n
abbrev anch (q : S.pt) := anchor p (P.stalk q) s n

def act (q : S.pt) :
    (stalk p P s n q).Hom (G.tray (stalk p P s n) q) :=
  lift (fits_germs _ (fun _ => fits ..) q)
    (G.prescribeRes _ P (anch p P s n) q)

lemma constraint : G.ResConstraint (stalk p P s n) P (anch p P s n) (act p P s n) :=
  fun _ => lift_anchor ..

lemma isCoaction : G.IsTrayCoaction (act p P s n) where
  counit q := ext ((constraint p P s n).counit q)
  coassoc q := ext ((constraint p P s n).coassoc q)

end Sheaf

/-- Period tray as a sheaf. -/
@[implicit_reducible]
def sh : TraySh S := .ofCoalgebra (Sheaf.act p P s n) (Sheaf.isCoaction ..)

lemma sh_stalk (q) : (sh p P s n).stalk q = tray p (P.stalk q) s n := rfl

lemma sh_coact (q) : (sh p P s n).coact q = Sheaf.act p P s n q :=
  TraySh.ofCoalgebra_coact ..

lemma sh_at : (sh p P s n).At s.len := fun _ => tray_at p _ s n
lemma sh_safe (L) : (sh p P s n).Safe L := fun _ => tray_safe p _ L s n

/-- The anchor sheaf map. -/
def anchorSh : P.Hom (sh p P s n).res :=
  (sh p P s n).ofResConstraint P (Sheaf.anch p P s n) (fun q => by
    rw [sh_coact]; exact Sheaf.constraint p P s n q)

lemma anchorSh_stalk (q) :
    (anchorSh p P s n).stalk q = anchor p (P.stalk q) s n := rfl

variable {p P s n}

section ShMaps
attribute [local irreducible] tray
section

variable {B : TraySh T} {f : Geom T S}

/-- A way to construct maps out of the period sheaf across sites:
it suffices to have the sheaf property on anchors. -/
def anchoredMap (u : ∀ q, (tray p (P.stalk (f q)) s n).Hom (B.stalk q))
    (b : P.Map B.res f)
    (h : ∀ q, (u q).res.comp (anchor p (P.stalk (f q)) s n) = b.stalk q) :
    TraySh.Map f (sh p P s n) B :=
  .ofCoact u fun q =>
    ext (TraySh.res_coact_over (anchorSh p P s n) b u h q)

lemma anchoredMap_anchor (u : ∀ q, (tray p (P.stalk (f q)) s n).Hom (B.stalk q))
    (b : P.Map B.res f)
    (h : ∀ q, (u q).res.comp (anchor p (P.stalk (f q)) s n) = b.stalk q) :
    (anchoredMap u b h).res.pre (anchorSh p P s n) = b :=
  PLRingSh.Map.ext_stalk h

lemma sh_ext {u v : TraySh.Map f (sh p P s n) B}
    (h : u.res.pre (anchorSh p P s n) = v.res.pre (anchorSh p P s n)) : u = v :=
  TraySh.Map.ext fun q => ext (congrArg (·.stalk q) h)

variable (h : ∀ q, Fits p s n (B.stalk q)) (b : P.Map B.res f)

def liftSh : TraySh.Map f (sh p P s n) B :=
  anchoredMap (fun q => lift (h q) (b.stalk q)) b (fun _ => lift_anchor ..)

lemma liftSh_anchor :
    (liftSh h b).res.pre (anchorSh p P s n) = b :=
  by unfold liftSh; exact anchoredMap_anchor ..

include h in
theorem initial_sh :
    ∃! u : TraySh.Map f (sh p P s n) B,
      u.res.pre (anchorSh p P s n) = b :=
  ⟨liftSh h b, liftSh_anchor h b, fun _ hu => sh_ext (hu.trans (liftSh_anchor h b).symm)⟩

end

/-! ## Maps of period sheaves -/

variable (p s n)
variable {Q : PLRingSh.{_,v,v} T}
variable [∀ q, FontaineBase p (Q.stalk q).A] [∀ q, PMRoots p (Q.stalk q).log]
variable {f : Geom T S}

section
variable (u : P.Map Q f)

def mapSh : TraySh.Map f (sh p P s n) (sh p Q s n) :=
  anchoredMap (fun q => map p s n (u.stalk q)) (u.post (anchorSh p Q s n))
    (fun q => map_anchor p s n (u.stalk q))

lemma mapSh_app (q) : (mapSh p s n u).app q = map p s n (u.stalk q) := rfl

lemma mapSh_anchor :
    (mapSh p s n u).res.pre (anchorSh p P s n) = u.post (anchorSh p Q s n) :=
  by unfold mapSh; exact anchoredMap_anchor ..

lemma mapSh_isIso (h : u.IsIso) : (mapSh p s n u).IsIso :=
  fun q => map_isIso _ _ _ _ (h q)

lemma mapSh_id : mapSh p s n (.id P) = .id _ :=
  TraySh.Map.ext fun _ => map_id ..

lemma mapSh_comp {R : PLRingSh.{_,w,w} U}
    [∀ q, FontaineBase p (R.stalk q).A] [∀ q, PMRoots p (R.stalk q).log]
    {g : Geom U T} (v : Q.Map R g) :
    mapSh p s n (v.comp u) = (mapSh p s n v).comp (mapSh p s n u) :=
  TraySh.Map.ext fun q => map_comp p s n (u.stalk (g q)) (v.stalk q)

lemma mapSh_congr {f' : Geom T S} (v : P.Map Q f') (h : u.arrow = v.arrow) :
    (mapSh p s n u).arrow = (mapSh p s n v).arrow := by
  obtain rfl : f = f' := congrArg (·.base) h
  obtain rfl := PLRingSh.Map.arrow_injective h
  rfl

end

variable (P)

section
variable {s n} {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n)

def lowerSh : (sh p P s n).Hom (sh p P t m) :=
  anchoredMap (fun q => lower p (P.stalk q) k h) (anchorSh p P t m)
    (fun q => lower_anchor p (P.stalk q) k h)

lemma lowerSh_app (q) : (lowerSh p P k h).app q = lower p (P.stalk q) k h := rfl

lemma lowerSh_anchor :
    (lowerSh p P k h).res.pre (anchorSh p P s n) = anchorSh p P t m :=
  by unfold lowerSh; exact anchoredMap_anchor ..

lemma lowerSh_lowerSh {r : Cut} {d : ℕ} (k' : r ≤ t) (h' : d ≤ m) :
    (lowerSh p P k h).post (lowerSh p P k' h') = lowerSh p P (k'.trans k) (h'.trans h) :=
  TraySh.Map.ext fun q => lower_lower p (P.stalk q) k h k' h'

variable {P} in
lemma lowerSh_mapSh (u : P.Map Q f) :
    (mapSh p s n u).post (lowerSh p Q k h) = (mapSh p t m u).pre (lowerSh p P k h) :=
  TraySh.Map.ext fun q => lower_map p k h (u.stalk q)

end

lemma lowerSh_self : lowerSh p P (le_refl s) (le_refl n) = .id _ :=
  TraySh.Map.ext fun q => lower_self p (P.stalk q) s n

lemma sheets_pow {A : S.pt → Type*} [∀ q, Monoid (A q)] (a : Sheets A) [a.HasMul] (n : ℕ) :
    a.Map a (fun _ x => x ^ n) := by
  intro U s h
  induction n with
  | zero => simp only [pow_zero]; exact a.good_one U
  | succ n ih => simp only [pow_succ]; exact ih.mul h

def powerSh : (sh p P .coarse n).res.Hom (sh p P .coarse n).res :=
  .ofVertical (fun q => power p (P.stalk q) n)
    (sheets_pow (sh p P .coarse n).res.A.sheets p)
    (sheets_pow (sh p P .coarse n).res.log.sheets p)

lemma powerSh_stalk (q) : (powerSh p P n).stalk q = power p (P.stalk q) n := rfl

def φSh : (sh p P .coarse n).Hom (sh p P .coarse n) :=
  anchoredMap (fun q => φ p (P.stalk q) n)
    ((powerSh p P n).pre (anchorSh p P .coarse n))
    (fun q => congrArg (·.comp (anchor p (P.stalk q) .coarse n)) (φ_res p (P.stalk q) n))

lemma φSh_app (q) : (φSh p P n).app q = φ p (P.stalk q) n := rfl

lemma φSh_res : (φSh p P n).res = powerSh p P n :=
  PLRingSh.Map.ext_stalk fun q => φ_res p (P.stalk q) n

variable {P n} in
lemma φSh_natural {m : ℕ}
    (u : TraySh.Map f (sh p P .coarse n) (sh p Q .coarse m)) :
    u.post (φSh p Q m) = u.pre (φSh p P n) :=
  TraySh.Map.ext fun q =>
    φ_natural (P := P.stalk (f q)) (Q := Q.stalk q) p (n := n) (m := m) (u.app q)

/-! ## Power representatives are sheaf maps -/

lemma sheets_lift {A B D : S.pt → Type*} [∀ q, Monoid (B q)]
    {a : Sheets A} {b : Sheets B} {d : Sheets D} [b.HasMul]
    {f : ∀ q, A q → D q} (hf : a.Map d f)
    {r : ∀ q, B q → D q} (hr : b.Map d r) (hs : ∀ q, Surjective (r q))
    (k : ℕ) {u : ∀ q, A q → B q}
    (h : ∀ q x y, r q y = f q x → u q x = y ^ k) :
    a.Map b u := by
  intro U z hz
  refine b.locality fun p w => ?_
  obtain ⟨y,hy⟩ := hs p (f p (z p w))
  obtain ⟨V,v,i,hv,t,ht,-,he⟩ := hr.local_lift (hf hz) hy
  refine ⟨V,v,i,hv, ?_⟩
  simp only [fun q w => h q _ _ (he q w)]
  exact sheets_pow b k ht

lemma τ_src :
    P.A.sheets.Map (sh p P s n).src.A.sheets
      (fun q x => equiv p (P.stalk q) s n (τ p (P.stalk q).A s.len n x)) :=
  sheets_lift (anchorSh p P s n).vertical_ring
    (sh p P s n).red.vertical_ring
    (fun q => (tray p (P.stalk q) s n).red_ring_surjective)
    (p^n) (fun q => τ_lift (p := p) (P := P.stalk q) (s := s) (n := n))

lemma symbol_sheets :
    P.log.sheets.Map (sh p P s n).mon (fun q => symbol p (P.stalk q) s n) :=
  sheets_lift (anchorSh p P s n).vertical_log
    (sh p P s n).red.vertical_log
    (fun q => (tray p (P.stalk q) s n).red_map_surjective)
    (p^n) (fun q => symbol_lift (p := p) (P := P.stalk q) (s := s) (n := n))

/-! ## Constant source -/

variable (K : PLRing.{w,w}) [FontaineBase p K.A] [PMRoots p K.log]

variable (S) in
def constAnchor :
    (PLRingSh.const S K).Hom (TraySh.const S (tray p K s n)).res :=
  (TraySh.constResInv ..).pre (.const _ (anchor p K s n))

lemma constAnchor_stalk (q) :
    (constAnchor S p s n K).stalk q = anchor p K s n := rfl

section

variable {p s n K} {B : TraySh T}

def constAnchoredMap (u : ∀ q, (tray p K s n).Hom (B.stalk q))
    (b : (PLRingSh.const S K).Map B.res f)
    (h : ∀ q, (u q).res.comp (anchor p K s n) = b.stalk q) :
    TraySh.Map f (TraySh.const S (tray p K s n)) B :=
  .ofCoact u fun q =>
    ext (TraySh.res_coact_over (constAnchor S p s n K) b u h q)

lemma constAnchoredMap_anchor (u : ∀ q, (tray p K s n).Hom (B.stalk q))
    (b : (PLRingSh.const S K).Map B.res f)
    (h : ∀ q, (u q).res.comp (anchor p K s n) = b.stalk q) :
    (constAnchoredMap u b h).res.pre (constAnchor S p s n K) = b :=
  PLRingSh.Map.ext_stalk h

end

variable {K} (u : (PLRingSh.const S K).Map Q f)

/-- Period map from a constant source. -/
def constants : TraySh.Map f (TraySh.const S (tray p K s n)) (sh p Q s n) :=
  constAnchoredMap (fun q => map p s n (P := K) (u.stalk q))
    (u.post (anchorSh p Q s n))
    (fun q => map_anchor p s n (P := K) (u.stalk q))

lemma constants_app (q) :
    (constants p s n u).app q = map p s n (P := K) (u.stalk q) := rfl

lemma constants_anchor :
    (constants p s n u).res.pre (constAnchor S p s n K) = u.post (anchorSh p Q s n) :=
  by unfold constants; exact constAnchoredMap_anchor ..

end ShMaps

variable (p P s n)

lemma τ_sheets :
    P.A.sheets.Map (sh p P s n).sheets (fun q => τ p (P.stalk q).A s.len n) :=
  (sh p P s n).map_src.comp (τ_src p P s n)

/-- Without logs on the constants: a global ring action induces a
global period-ring action. -/
lemma global_map {R : Type v} [CommRing R] [FontaineBase p R]
    (f : ∀ q, R →+* (P.stalk q).A)
    (h : ∀ x, P.A.sheets.Global (fun q => f q x))
    (x : PD p R s.len n) :
    (sh p P s n).sheets.Global (fun q => PD.map p s.len n (f q) x) := by
  let K : PLRing.{v,v} := ⟨R, ⟨PUnit, 1⟩⟩
  have : PMRoots p K.log := {
    cancel := inferInstanceAs (IsCancelMul PUnit)
    surj := fun _ _ => ⟨1,rfl⟩
    rel := fun _ _ => ⟨1,rfl,rfl⟩ }
  let u : (PLRingSh.const S K).Hom P :=
    .ofVertical (fun q => ⟨f q, 1, fun _ => (map_one _).trans (map_one _).symm⟩)
      (Sheets.map_from_const h)
      (fun _ _ _ => P.log.sheets.good_one _)
  exact (constants p s n u).const_global x

/-! ## Underlying ring sheaf -/

/-- Forgetting filtration and log. -/
@[implicit_reducible]
def PDSh : RingSh S where
  stalk q := PD p (P.stalk q).A s.len n
  sheets := (sh p P s n).sheets
  good_zero := (sh p P s n).sheets.good_zero _
  good_add := Sheets.Good.add (a := (sh p P s n).sheets)
  good_neg := Sheets.Good.neg (a := (sh p P s n).sheets)
  good_one := (sh p P s n).sheets.good_one _
  good_mul := Sheets.Good.mul (a := (sh p P s n).sheets)

lemma sh_cdga : (sh p P s n).cdga = .only (PDSh p P s n) := rfl

section
variable {R : Type v} [CommRing R] [FontaineBase p R]
variable (f : ∀ q, R →+* (P.stalk q).A) (h : ∀ x, P.A.sheets.Global (fun q => f q x))
variable (g : Geom S T)

/-- Period map on rings from any global constants, across sites. -/
def ofConst :
    RingSh.Map g (.const T (PD p R s.len n)) (PDSh p P s n) where
  stalk q := PD.map p s.len n (f q)
  good := by
    change (g.pullSheets (.const T _)).Map _ _
    rw [Geom.pull_const]
    exact Sheets.map_from_const (global_map p P s n f h)

lemma ofConst_stalk (q) :
    (ofConst p P s n f h g).stalk q = PD.map p s.len n (f q) := rfl

end

end OAI.NumberTheory.Transcendence.Deep.PM
