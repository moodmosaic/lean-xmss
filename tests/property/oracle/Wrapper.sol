// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.20;

import {LeanXmss} from "./LeanXmss.sol";

/// The two code-hash checks of the library, behind external functions.
/// `oracle/frames.py` builds this beside a copy of `evm/src`.
contract Wrapper {
    function isValid(address verifier) external view returns (bool) {
        return LeanXmss.isValidVerifier(verifier);
    }

    function requireValid(address verifier) external view returns (address) {
        return address(LeanXmss.requireValidVerifier(verifier));
    }
}
