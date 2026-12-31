module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Glass
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Horizontal glass — rank case

The active viewer of a rank year is literally slot amplification
of the rank model; in particular all coefficients at this *single* year
are on these arithmetic cuts and available on slot supports.
`inlet` authenticates entering a viewer as a target.
And `on_slots` authenticates outgoing: the slot-amplification
formula with these slot cuts as source slots. Thus for instance
`Inlet.leg` on an actual target will calculate the full leg on these
cuts.

Also: rank's passive porthole is not a choice up to abstract wire
system with no control on coefficients. We use *the* expansion:
same wires, all physical arrows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

open scoped Ac
open ArithmeticShtukas.Vitrine WireSys

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {B : ChartBook Ω}
    {S : WireSys K} {M : PackOn B K} (d : RankDress S M)

abbrev lens : TFun d.armor.B.N d.m.cat := d.m.wire.contract

theorem lens_full : d.lens.toAF.Full := d.m.wire.contract_full

theorem lens_faithful : d.lens.toAF.Faithful := d.m.wire.contract_faithful

/-- Arithmetic coefficients of this rank year. -/
@[implicit_reducible] def plate : Porthole d.lens.toAF where
  ten := d.lens.wireSys.ten
  W := 1
  pos := one_pos
  unit := ((len _).iso d.lens.unit.symm).trans (len_tUnit _)
  sz x Y := (d.lens.wireSys.len_cyl Y x).trans (congrArg (_ * ·)
    (((len _).sb_top _).trans (div_one _).symm))

/-- Cut across expansion — literal identification of all physical cuts
with the given wire system. -/
def plateCut : S.Emb (d.plate.pull d.expand).sys where
  toHom := d.m.cut.toHom
  app_cyl Y X x := by
    refine (d.m.cut.app_cyl _ _).trans ?_
    exact ((d.lens.wireSys.toPP.map_aid (X := d.expand (X ⊗ₒ Y)) _)).symm
  rk_app x := (div_one _).trans (d.m.cut.rk_app x)

theorem plateCut_apply {X} (x : S.pred X) : d.plateCut x = d.m.cut x := rfl

theorem plateCut_onto : d.plateCut.Surjective := d.m.surjective

abbrev pack : PackOn B d.armor.B.N := M.after d.expand

/-- Send its slots on to the full model category (literal identity on batteries). -/
def consign : d.pack.Transport (M.after d.m.wire) (.id _) d.lens where
  bat _ := .refl _
  ren h := by
    change d.m.wire.map _ ≫ₐ aid _ = aid _ ≫ₐ _
    erw [Mor.seq_aid, Mor.aid_seq]
    rfl
  join h := by
    change (_ ≫ₐ _) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ _ ≫ₐ d.lens.map (aid _ ≫ₐ _)
    erw [tMap_aid, Mor.seq_aid, Mor.aid_seq, Mor.aid_seq]
    rfl

/-- Accounting for definitional mismatch due to normalization by 1. -/
def unscale : d.plate.sys.Emb d.lens.wireSys where
  toHom := .id _
  app_cyl _ _ _ := rfl
  rk_app _ := (div_one _).symm

variable [Reamp.{0}]

abbrev ream : d.plate.sys.Amplifier d.pack (d.armor.port ()).sys :=
  (d.console.amp.pull d.consign).pre d.unscale

theorem ream_close (i) {X} (x : d.plate.sys.pred (d.pack.bat i ⊗ₒ X)) :
    d.ream.close i x = d.console.amp.close i
      ((ofCategory _).map (d.lens.mul (d.pack.bat i) X).inv x) := by
  refine ((d.console.amp.pull_spec d.consign).close _ x).trans ?_
  change d.console.amp.close i ((ofCategory _).map ((d.lens.mul (d.pack.bat i) X).inv ≫ₐ aid _ ⊗ₐ aid _) x) = _
  erw [tMap_aid, Mor.seq_aid]

/-- The viewer presents exactly these slot semantics. -/
def glass : Glass (a := d.armor) () d.plate where
  book := B
  pack := d.pack
  amp := d.ream
  full := by
    intro X y
    obtain ⟨i,x,h⟩ := d.console.full (X := d.lens X) y
    refine ⟨i,(ofCategory _).map (d.lens.mul (d.pack.bat i) X).hom x,?_⟩
    erw [ream_close, (ofCategory _).toPP.map_inv_hom]
    exact h
  dances := ((d.console.amp.pull_spec d.consign).dances d.console.dances).pre _

/-- Along the expansion, exactly one-for-one slot agreement. -/
theorem on_slots (i) {X} (x : S.pred (M.bat i ⊗ₒ X)) :
    d.direct.close i x =
      d.glass.amp.close (X := d.expand X) i (d.plateCut x) :=
  (d.console.amp.upstream_close i (d.m.cut x)).trans (d.ream_close _ _).symm

theorem on_base {X} (x : S.pred X) :
    d.direct.base x = d.glass.amp.base (X := d.expand X) (d.plateCut x) :=
  (d.base x).trans ((d.console.amp.pull_spec d.consign).base (X := d.expand X) _).symm

def inlet : Inlet d.glass d.shine where
  emb := d.plateCut
  onto x := d.plateCut_onto x
  slot := .id _
  changes := Amplifier.onward M d.expand
  embeds x := d.on_base x
  closes i X x := by
    refine (d.on_slots i x).trans ?_
    change _ = d.glass.amp.close (X := d.expand X) i
      (d.plate.sys.map (aid _ ≫ₐ aid _ ⊗ₐ aid _) (d.plateCut x))
    erw [Mor.aid_seq, tMap_aid, d.plate.sys.toPP.map_aid]

theorem inlet_reads {X} (x : S.pred X) : d.inlet.reads.sp x = d.plateCut x := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
